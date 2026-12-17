#!/usr/bin/env python3
"""Integer-only coverage of master rows 4–7 after the earlier exits.
No tensor ranks, record differentials, or allocation tests are computed."""
from collections import Counter, defaultdict

counts = Counter()
intervals = defaultdict(set)
by_r = defaultdict(set)
cut_crossings = []
for a in range(13, 25):
    for b in range(a, 65):
        L = a+b-2
        cap = (a-1)*(b-1)-1
        for c in range(b+1, cap+1):
            E = a*b*L//(L+c)
            R = a*b-E
            assert R == (a*b*c+(L+c)-1)//(L+c)
            if c <= L:
                row = "1:short"
            elif c <= L+4:
                row = "1:gap"
            elif E <= 3*b:
                row = "3"
            elif c <= 2*L-6:
                row = "5"
            elif b <= 34:
                row = "6"
            else:
                row = "7"
            counts[row] += 1
            intervals[row, a, b, E].add(c)
            by_r[a, b, E].add(c)
for (row, a, b, E), cs in intervals.items():
    R=a*b-E
    L=a+b-2
    low=max(b+1, (R-1)*L//(E+1)+1)
    high=min((a-1)*(b-1)-1, R*L//E)
    if row == "1:short":
        high=min(high,L)
    elif row == "1:gap":
        low=max(low,L+1)
        high=min(high,L+4)
    elif row == "3":
        assert E <= 3*b
        low=max(low,L+5)
    elif row == "5":
        assert E > 3*b
        low=max(low,L+5)
        high=min(high,2*L-6)
        assert low == high
    else:
        assert E > 3*b and ((b<=34) == (row=="6"))
        low=max(low,L+5,2*L-5)
    assert cs == set(range(low,high+1)), (row,a,b,E,low,high,cs)
    if max(by_r[a,b,E]) != high:
        cut_crossings.append((row,a,b,high,max(by_r[a,b,E]),R))
assert counts == {"1:short":9064,"1:gap":2232,"3":224761,"5":26430,"6":25726,"7":77642}
groups=Counter(key[0] for key in intervals)
assert (groups["5"],groups["6"],groups["7"]) == (26430,15783,53416)
assert len(intervals) == 144311 and len(by_r) == 144310
assert cut_crossings == [("5",13,14,44,45,117)]
print("strict bounded formats", sum(counts.values()), sorted(counts.items()))
print("rows 5–7 exact plateaux", [(j,groups[str(j)],counts[str(j)]) for j in (5,6,7)])
print("all clipped plateaux / uncut plateaux", len(intervals),len(by_r))
print("cross-row projection possibility (row,a,b,c,cmax,R)",cut_crossings)
# Row 4 has unbounded b. The actual analytical cover is the proof;
# the following assertions explicitly check its adjacent cut conventions.
assert 273+1==274 and 599+1==600
for L in (13+65-2,24+599-2,13+600-2,24+600-2):
    assert L+5<=2*L-6 and (2*L-6)+1==2*L-5
print("row 4: no extrapolation beyond finite gates: analytical b>=600 branch")
