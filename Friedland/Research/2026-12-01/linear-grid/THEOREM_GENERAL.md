# General linear-coordinate and universal finite-field certificate lemma for 3-tensor tangent spanning

**Date:** 2026-12-01. **Status:** complete elementary mathematical proof, not Lean-kernel checked. This is a conditional certificate-translation theorem. It does **not** establish full tangent rank for formats where that is open, and does **not** prove Friedland's conjecture.

## Precise statement

Let `a,b,c,r` be positive integers, `N=abc`, `B=max(b+c,a+c,a+b)`, and consider r triples of vectors `(x_t,y_t,z_t)` of dimensions a,b,c. Form the `N x r(a+b+c)` affine tangent coefficient matrix `A(x,y,z)` with entries

    A[(i,j,k), (t,u,i0)] = [i=i0] y[t,j] z[t,k],
    A[(i,j,k), (t,v,j0)] = [j=j0] x[t,i] z[t,k],
    A[(i,j,k), (t,w,k0)] = [k=k0] x[t,i] y[t,j].

Then the following are equivalent:

(1) There are complex coordinates such that `rank_C A = N`.

(2) There are **nonnegative integer** coordinates, each at most `B`, such that `rank_C A = N`.

(3) For **any prime** `p > max(B, N!)`, there are coordinates in `F_p`, represented by integers `0,...,p-1`, such that `rank_(F_p) A=N`.

The implication (3) => (2) is not obtained by using the *same* coordinates; both follow from (1). In general the coordinate bound `B` is independent of r. For the square ordered format `3 <= a <= m` and `b=c=m`, `B=2m`.

## Proof of individual-coordinate degree bounds

Assume (1). There is a fixed `N x N` minor with nonzero determinant `F`. Because the tangent entries have coefficients 0 or 1 and are products of two distinct coordinate symbols, `F` is a nonzero integer-coefficient polynomial.

As a determinant, `F` is multilinear in its **columns**. For each selected point index t, the variable `x[t,i]` occurs only in the b columns `(t,v,j0)` and the c columns `(t,w,k0)`, each with degree at most 1 in that variable. Hence

    deg_(x[t,i]) F <= b+c.

Likewise `y[t,j]` occurs in at most a columns `(t,u,i0)` and c columns `(t,w,k0)`, and `z[t,k]` in at most a columns `(t,u,i0)` and b columns `(t,v,j0)`. Therefore

    deg_(y[t,j]) F <= a+c,
    deg_(z[t,k]) F <= a+b.

Each individual variable of F has degree at most B.

## (1) => (2): nonzero polynomial on the small integer box

**Finite-grid lemma.** For a field k, a nonzero polynomial f in s variables, with degree at most d in *each* variable, has a nonzero evaluation on `S^s` for any subset S of k with |S|>d. Proof: induction on the number of variables. Treat f as a polynomial in the last variable; if f vanished on all S^s, then each coefficient polynomial would vanish on S^(s-1), since a degree<=d univariate polynomial has >d roots only when zero. Apply induction.

Apply this lemma over C to F and `S={0,1,...,B}`. Since each variable has degree <=B and S contains B+1 distinct complex numbers, there exist nonnegative integer coordinates <=B with F!=0. Therefore A has full complex row rank. This proves (2), and the reverse is immediate.

## (1) => (3): a single explicit universal characteristic threshold

The determinant F expands as a sum of at most N! signed products of N matrix entries. Each entry is zero or a degree-two monomial with coefficient +1. Thus **every integer coefficient of F has absolute value <= N!** (cancellations may make it smaller).

Let p be any prime > max(B,N!). Since F is nonzero, some coefficient is an integer c with `0<|c|<=N!<p`. Hence the reduction of F modulo p is a nonzero polynomial over F_p. The individual-variable degree bounds persist and are strictly below p. Apply the finite-grid lemma on the full `F_p` grid (p values in each variable). There exist coordinates in F_p with nonzero minor, proving (3).

Conversely, if A has full rank over F_p at a finite-field tuple, lift its entries to integers in `[0,p-1]`. The corresponding integer N x N minor is not divisible by p, hence nonzero in Z, so the complex tangent matrix at those lifted integer coordinates also has full row rank. Thus (3) implies (1).

## Application to the open Friedland square statement

The exact H2 of PR #169348 asks that for `3<=a<=m`, a tangent-full witness at

    r = ceil(a*m*m/(a+2*m-2))

have bounded nonnegative integer coordinates `<=2*a*m*m`. The lemma shows that whenever *any* full-complex-tangent certificate exists, one can in fact use coordinates `<=2m`, a much smaller bound. In particular a generic-complex surjectivity proof for each outstanding `a>=8` format suffices to construct the same bounded-integral witness that the Lean statement requires. **This does not supply the missing generic-complex surjectivity proof**.

For `a=4`, the separate stronger theorem `THEOREM.md` adds two full-rank hyperplane conditions needed to carry a width-increase induction. All three conditions can be satisfied simultaneously with coordinates `<=2m+6`, while tangent-fullness alone already admits `<=2m`.

## Validation and limits

The `verify_general_grid.py` standard matrix code performs exact Gaussian elimination modulo 101 and records sample full-rank integer witnesses inside `0..B` for the finite formats (4,m,m), m=3..9, and (7,m,m), m=7..9. These 10 finite cases are not the all-format proof, nor are they evidence that all untested formats are nondefective. The mathematical proof is the determinant/multivariate-grid argument above. The external generalized conjecture remains open, and neither implication nor the all-width a=4 result has been checked in Lean in this work.
