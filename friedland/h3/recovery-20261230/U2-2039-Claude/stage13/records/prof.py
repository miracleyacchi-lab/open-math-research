import sys, collections
sys.path.insert(0,'/home/claude/results')
import census_after1326 as C
from census_after1326 import *
def reason(a,b,c,r):
    E=a*b-r; l=L(a,b); d=nsub(E,l)
    if not(E<=3*b and l+5<=c): return 'guard'
    if E%a==0 or E%b==0: return 'divisible'
    if not E<d*d: return 'Edd(tail1075)'
    if range1030(a,b,E,d): return 'range1030'
    if band1017(a,b,E,d): return 'band1017'
    if shortWidth1034(a,b,E,d): return 'shortWidth1034'
    if region1086(a,b,E,d,r,c): return 'region1086'
    if further1094(a,b,E,d): return 'further1094'
    if extra1105(a,b,E,d): return 'extra1105'
    if active1263(a,b,l,E,r): return 'active1267'
    if covers1292(a,b,d): return 'covers1292'
    if new1314(a,b,E,d): return 'new1314'
    if band5(a,b,d): return 'band5'
    if band1325(a,b,c,E,d): return 'band1325'
    if closed_by_model(a,b,c,r,E,d): return 'bandModel'
    return 'REMAINS'
lo,hi=int(sys.argv[1]),int(sys.argv[2]); alist=eval(sys.argv[3])
cnt=collections.Counter()
for a in alist:
    for b in range(max(a,lo),hi):
        for c,r in right_ends(a,b):
            l=L(a,b); E=a*b-r; d=nsub(E,l)
            central=(a<=8 and b>=41 and l+5<=c and c+6<=2*l and E<=3*b and (l+b<=E or (a==5 and 4*b+8<5*d)))
            cnt[(a, 'CENTRALMIN' if central else reason(a,b,c,r))]+=1
for k,v in sorted(cnt.items()): print(k,v)
