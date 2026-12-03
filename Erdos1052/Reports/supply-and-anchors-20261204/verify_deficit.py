"""Check the source deficit and the marked-forest polynomial on exact inputs."""
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import importlib.util

root = Path(__file__).resolve().parent
previous = root.parent / "global-budget-20261204" / "replay.py"
spec = importlib.util.spec_from_file_location("previous_exact_factors", previous)
checked = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checked)


@cache
def factor(value):
    if value in checked.factors:
        return checked.factors[value]
    assert value <= 10**7
    rem = value
    out = Counter()
    p = 2
    while p * p <= rem:
        while rem % p == 0:
            out[p] += 1
            rem //= p
        p = 3 if p == 2 else p + 2
    if rem > 1:
        out[rem] += 1
    assert prod(q**v for q,v in out.items()) == value
    return out


def source_data(source, ell):
    occurrences = Counter()
    ordinary = {}
    todo = [source]
    seen = set()
    while todo:
        raw = todo.pop()
        local = {p:v for p,v in factor(raw).items() if p not in (2,ell)}
        ordinary[raw] = local
        occurrences.update(local)
        new = set(local) - seen
        seen.update(new)
        todo.extend(p+1 for p in new)
    return seen, ordinary, occurrences


def audit(ell, exponent):
    y = ell**exponent + 1
    labels, ordinary, multiplicities = source_data(y, ell)
    # All actual source prime divisors are strictly smaller than y-1
    # since y is even, preventing a source value from being a vertex successor.
    assert y not in {p+1 for p in labels}
    h = sum(factor(p+1).get(2,0) for p in labels)
    w = {p:factor(p+1).get(ell,0) for p in labels}
    k = factor(y)[2]
    deficit = exponent - sum(w.values())
    surplus = prod(p**(v-1) for p,v in multiplicities.items())
    abundance = prod((Fraction(p+1,p) for p in labels), start=Fraction(1))
    assert ell**deficit == 2**(k+h)*surplus/(abundance*Fraction(y,y-1))
    assert deficit >= 1 and exponent < (8 if ell == 5 else 80)*deficit*ell**deficit

    levels = sorted(set(w.values()) - {0})
    cuts = 0
    for reverse in [False, True]:
        incoming = {}
        all_parents = [y] + sorted([p+1 for p in labels], reverse=reverse)
        if reverse:
            all_parents = all_parents[1:] + [y]
        for parent in all_parents:
            for child in ordinary[parent]:
                incoming.setdefault(child,parent)
        fixed = {}
        children = {}
        for parent in all_parents:
            children[parent] = [p for p in ordinary[parent] if incoming[p] == parent]
            fixed[parent] = prod(p**(v-int(incoming[p] == parent))
                                 for p,v in ordinary[parent].items())
        assert prod(fixed.values()) == surplus
        for cutoff in levels + [exponent + 1]:
            values = {}
            for p in sorted(labels):
                coefficient = 0 if w[p] >= cutoff else ell**w[p]
                values[p] = (2**factor(p+1)[2]*coefficient*fixed[p+1]
                             *prod(values[q] for q in children[p+1])-1)
            evaluated = 2**k*fixed[y]*prod(values[q] for q in children[y])
            if cutoff > exponent:
                assert evaluated == y
            else:
                assert evaluated % 2 == 0 and (evaluated-1) % ell**cutoff == 0
                small = sum(v for v in w.values() if v<cutoff)
                bound = (2*Fraction(3,2)**len(labels)*2**(k+h)
                         *surplus*ell**small)
                assert 0 < abs(evaluated-1) <= bound
                assert cutoff <= 3*deficit+1+small
                cuts += 1
    return deficit, cuts


def depth_certificates(a,e):
    sources = (2**a+1,5**e+1)
    seen = [set(),set()]
    multiplicities = [Counter(),Counter()]
    raw = [[n] for n in sources]
    k = 0
    while 5**(k+1) <= sources[0]:
        k += 1
    for depth in range(100):
        next_raw = [[],[]]
        for i in range(2):
            for n in raw[i]:
                ordinary = {p:v for p,v in factor(n).items() if p not in (2,5)}
                multiplicities[i].update(ordinary)
                new = set(ordinary)-seen[i]
                seen[i].update(new)
                next_raw[i].extend(p+1 for p in new)
        # All costs at a discovered label are computable without factoring its
        # successor. The small replay database is used only for convenience.
        cost = sum(factor(p+1)[2] for p in seen[0])+sum(
            factor(p+1)[2]-int(5 in factor(p+1)) for p in seen[1])
        shared = sum(factor(p+1).get(5,0) for p in seen[0]&seen[1])
        excess = sum(sum(m.values())-len(m) for m in multiplicities)
        if 5*e*2**cost*5**shared*12**excess >= 122*k*sources[0]*5**excess:
            return depth
        if not any(next_raw):
            return None
        raw = next_raw
    raise AssertionError("unexpectedly deep finite test")


def pure_source_penalty_depth(exponent, binary_charge):
    y = 5**exponent+1
    raw, seen, incoming = [y], set(), Counter()
    for depth in range(100):
        next_raw = []
        for n in raw:
            ordinary = {p:v for p,v in factor(n).items() if p not in (2,5)}
            incoming.update(ordinary)
            new = set(ordinary)-seen
            seen.update(new)
            next_raw.extend(p+1 for p in new)
        h = sum(factor(p+1)[2] for p in seen)
        excess = sum(incoming.values())-len(incoming)
        # This certificate uses no v5(p+1) from the five-source tree.
        if 20*5**exponent*2**(1+h)*12**excess >= 61*y*5**(binary_charge+excess):
            return depth
        if not next_raw:
            return None
        raw = next_raw
    raise AssertionError("unexpectedly deep finite test")


def main():
    checked.validate()
    sources = {(ell,t) for ell in (3,5,7,11,13,17,19,23,29,31)
               for t in range(1,16) if ell**t+1 <= 10**7}
    sources.update((5,t) for t in range(1,100) if 5**t+1 in checked.factors)
    total_cuts = 0
    five_deficits = {}
    for ell,t in sorted(sources):
        d, count = audit(ell,t)
        total_cuts += count
        if ell == 5:
            five_deficits[t] = d

    pairs = 0
    pure_selected = Counter()
    pure_high = Counter()
    by_depth = Counter()
    high_by_depth = Counter()
    certified = eligible = eligible_certified = high = high_certified = 0
    for a,e in product(range(1,181),five_deficits):
        if 2**a+1 not in checked.factors:
            continue
        u2,_,m2 = source_data(2**a+1,5)
        u5,_,m5 = source_data(5**e+1,5)
        xb = factor(2**a+1).get(5,0) + sum(factor(p+1).get(5,0) for p in u2)
        shared = sum(factor(p+1).get(5,0) for p in u2 & u5)
        b5 = factor(2**a+1).get(5,0) + sum(factor(p+1).get(5,0) for p in u2|u5)
        assert e-b5 == five_deficits[e] - xb + shared
        assert 5**xb <= 2**a+1
        if b5 >= e:
            assert e < 8*(xb-shared)*5**(xb-shared)
        # Strict integer form of the monotone criterion (11).
        cost = sum(factor(p+1)[2] for p in u2) + sum(
            factor(p+1)[2] - int(5 in factor(p+1)) for p in u5)
        excess = sum(m2.values()) - len(m2) + sum(m5.values()) - len(m5)
        binary = 2**a+1
        k = 0
        while 5**(k+1) <= binary:
            k += 1
        certificate = (5*e*2**cost*5**shared*12**excess >=
                       122*k*binary*5**excess)
        assert not certificate or b5 < e
        certified += certificate
        s = a//2
        selected = (a%4 == 2 and s>3 and s<=89 and s%5 and s%9 and
                    all(q%8 in (1,3) for q in factor(s)) and
                    e in (43,61,67,73,79))
        if selected:
            pure_depth = pure_source_penalty_depth(e,xb)
            pure_selected[pure_depth] += 1
            assert pure_depth is None or b5<e
            depth = depth_certificates(a,e)
            assert (depth is not None) == certificate
            by_depth[depth] += 1
            eligible += 1
            eligible_certified += certificate
            roots = {p for p in factor(binary) if p not in (2,5)}
            direct = prod(q**v for p in roots for q,v in factor(p+1).items()
                          if q not in (2,5))
            if direct > 10000*s*s:
                pure_high[pure_depth] += 1
                high_by_depth[depth] += 1
                high += 1
                high_certified += certificate
        pairs += 1

    repeated = 0
    for number in checked.KNOWN:
        support = checked.factors[number]
        hubs = {2} | {p for p,t in support.items() if t>1}
        for ell in hubs-{2}:
            t = support[ell]
            self_vertices = set()
            raw = [ell**t+1]
            while raw:
                n = raw.pop()
                new = set(factor(n))-hubs-self_vertices
                self_vertices.update(new)
                raw.extend(p+1 for p in new)
            returned = sum(factor(p+1).get(ell,0) for p in self_vertices)
            cross = t - returned
            assert cross >= 1 and t < 80*cross*ell**cross
            repeated += 1
    print("ordinary-source tests", len(sources), "nontrivial cuts", total_cuts)
    print("pair identities", pairs, "known repeated odd sources",repeated)
    print("integer certificate", certified, "/", pairs,
          "selected", eligible_certified, "/", eligible,
          "high", high_certified, "/", high)
    print("depth for selected",dict(by_depth),"depth for high",dict(high_by_depth))
    print("pure-penalty depths for selected",dict(pure_selected),"high",dict(pure_high))
    print("FIFTH_SUPPLY_PRUNING_CHECKED")


if __name__ == "__main__":
    main()
