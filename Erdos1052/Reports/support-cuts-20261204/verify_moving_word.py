"""Integer controls for varying nested unary blocks and their elimination bounds."""
from dataclasses import dataclass
from fractions import Fraction
from math import factorial, lcm, prod

import sympy as sp
from verify_scalar_forests import KNOWN, factors, resultant

x, y, u = sp.symbols("x y u")


@dataclass(frozen=True)
class Row:
    h: int
    w: int = 0
    children: tuple = ()


@dataclass(frozen=True)
class Slot:
    letters: tuple
    child: object


def affine(slot):
    H = sum(h for h, w in slot.letters)
    W = sum(w for h, w in slot.letters)
    # Letters are ordered along the directed (top down) path.
    A = 0
    for h, w in reversed(slot.letters):
        A = 2**h * 5**w * A + 1
    return H, W, A


def controls():
    for n, fs in KNOWN.items():
        assert prod(p**e for p, e in fs.items()) == n
        assert all(factors(p) == {p: 1} for p in fs)
        assert prod(p**e+1 for p, e in fs.items()) == 2*n


def wall(marks):
    def visit(p):
        if p in marks:
            letters = []
            for _ in range(marks[p]):
                fs = factors(p+1)
                children = [q for q, t in fs.items() if q not in (2, 5) for _ in range(t)]
                assert len(children) == 1
                letters.append((fs[2], fs.get(5, 0)))
                p = children[0]
            return Slot(tuple(letters), visit(p))
        fs = factors(p+1)
        return Row(fs[2], fs.get(5, 0), tuple(visit(q) for q in fs if q not in (2, 5)))

    return tuple(tuple(visit(q) for q in factors(source) if q not in (2, 5))
                 for source in (2**18 + 1, 5**4 + 1))


def check(roots, b0, exact=False):
    slots, residuals = [], []
    def walk(v):
        if isinstance(v, Slot):
            slots.append(v)
            walk(v.child)
        else:
            residuals.append(v)
            for c in v.children:
                walk(c)
    for root_list in roots:
        for root in root_list:
            walk(root)
    K = len(slots)
    charges = [affine(v) for v in slots]
    H = min(a for a, _, _ in charges)
    W = min(b for _, b, _ in charges)
    X, Y = 2**H, 5**W
    scales = [2**(a-H)*5**(b-W) for a, b, _ in charges]
    d = lcm(*scales)
    offsets = [d*A//s for s, (_, _, A) in zip(scales, charges)]
    U = min(offsets)
    deltas = [off-U for off in offsets]
    data = {id(v):(s, di) for v, s, di in zip(slots, scales, deltas)}
    base = 5**b0*prod(2**v.h * 5**v.w for v in residuals)
    exp_J = base*prod(scales)**(K+1)*prod(1+di for di in deltas)
    a0 = sum(v.h for v in residuals) + sum(a-H for a, b, A in charges)
    e0 = b0 + sum(v.w for v in residuals) + sum(b-W for a, b, A in charges)

    def evaluate(v):
        if isinstance(v, Slot):
            pn, den, child, count = evaluate(v.child)
            s, di = data[id(v)]
            assert child >= 3
            p = child
            for h, w in reversed(v.letters):
                p = 2**h * 5**w * p - 1
            assert Fraction(2,3)*s*X*Y*child <= p <= s*X*Y*child
            return s*(d*x*y*pn-den*(u+di)), d*den, p, count+1
        rows = [evaluate(z) for z in v.children]
        mult = 2**v.h * 5**v.w
        den = prod(r[1] for r in rows)
        return (mult*prod(r[0] for r in rows)-den, den,
                mult*prod(r[2] for r in rows)-1, sum(r[3] for r in rows))

    polys = []
    for i, side in enumerate(roots):
        rows = [evaluate(z) for z in side]
        c = (5**b0,2)[i]
        top = c*prod(r[0] for r in rows)
        den = prod(r[1] for r in rows)
        count = sum(r[3] for r in rows)
        assert count >= 1 and d**count % den == 0
        numeric = c*prod(r[2] for r in rows)
        assert top.subs({x:X,y:Y,u:U}) == numeric*den
        target = (1 + 2**a0*x**K, 1 + 5**e0*y**K)[i]
        poly = sp.Poly(top-den*target, u, x, y)
        assert all(poly.degree(t)<=K for t in (u,x,y))
        assert sum(abs(a) for a in poly.coeffs()) <= 2**(K+3)*exp_J**2
        assert numeric >= Fraction(2,3)**count*(X*Y)**count
        if exact:
            assert numeric == target.subs({x:X,y:Y})
        polys.append(poly)
    f, g = polys
    R = sp.Poly(sp.resultant(f.as_expr(), g.as_expr(), u), x, y)
    assert not R.is_zero and max(R.degree_list()) <= 2*K*K
    assert len(R.terms()) <= (2*K*K+1)**2
    assert max(abs(c) for c in R.coeffs()) <= factorial(2*K)*(2**(K+3)*exp_J**2)**(2*K)
    if exact:
        assert R.as_expr().subs({x:X,y:Y}) == 0
    # Independent fraction-free determinant after numerical evaluation.
    for xv, yv in ((2,5),(8,25),(3,7),(X,Y)):
        vps = [sp.Poly(p.as_expr().subs({x:xv,y:yv}),u) for p in polys]
        assert all(p.degree()==vp.degree() for p, vp in zip(polys,vps))
        vals = [list(reversed(list(map(int, p.all_coeffs())))) for p in vps]
        assert abs(resultant(*vals)) == abs(R.as_expr().subs({x:xv,y:yv}))
    return (K, len(R.terms()), max(R.degree_list()), max(deltas))


def main():
    controls()
    print("Known exact product controls", len(KNOWN))
    for marks in ({37:1,313:1},{109:1,313:2},{37:1,109:1,313:2},
                  {37:1,109:1,313:1,157:1}):
        print("Wall", marks, "(slots, terms, degree, max delta)",check(wall(marks),1,True))
    for j in (1,3,7,12):
        # Nested slots separated by a moving nonlinear branching vertex.
        fork = Row(j+1,j,(Slot(((2,1),),Row(2)),
                          Slot(((1,0),(1,j)),Row(2,1))))
        binary = (Slot(((1,1),),fork), Row(j+2,0))
        five = (Row(2,j,(Slot(((1,j+1),),Row(3)),)),)
        print("Nested synthetic j",j,check((binary,five),1))
    print("MOVING_WORD_PASS")


if __name__ == "__main__":
    main()
