"""Diagnostic counts for the three direct criteria. The Lean proofs use no sampling."""
from collections import Counter
import json


def counts(limit):
    out = Counter()
    for b in range(5, limit + 1):
        for c in range(b + 2, 2*(b-1)):
            r = (3*b*c + b+c)//(b+c+1)
            u, k, R, J = 2*b-r, 2*r-3*b, r-c, 3*c-2*r
            assert min(u,k,R,J)>0 and u*J<=2*R*k
            d, A = divmod(u,k)
            e, B = divmod(R,J)
            D = J-B
            if d<e or (e<d and e>0) or (d==e and (A==0 or B==0)) or (
                    u<k and R<J and k-u<=u and R<=J-R):
                out['previous_direct'] += 1
            elif d!=e:
                assert d==1 and e==0 and D<=B and k<=u<2*k
                out['one_zero'] += 1
            elif A*D<=r:
                out['equal_capacity'] += 1
            elif d==0 and A*D-min(k-A,A)*min(B,D)<=r:
                assert A==u and B==R and 0<A<k and 0<B<J
                out['selected_product'] += 1
            elif 26*b<15*r and 4*r<7*b:
                out['other_strip'] += 1
            else:
                out['other_outside'] += 1
    assert sum(out.values()) == (limit-4)*(limit-3)//2
    return dict(sorted(out.items()))


if __name__=='__main__':
    print(json.dumps(counts(500), sort_keys=True))
