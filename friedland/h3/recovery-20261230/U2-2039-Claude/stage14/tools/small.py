import sys, collections
sys.path.insert(0,'/home/claude/results'); sys.path.insert(0,'/home/claude/u2work/deliver8/tools')
from census_after1326 import *
import residual_after1328 as Rz
cnt=collections.Counter(); ex=collections.defaultdict(list)
alist=eval(sys.argv[3])
for a in alist:
  for b in range(int(sys.argv[1]),int(sys.argv[2])):
    for c,r in right_ends(a,b):
        l=a+b-2; E=a*b-r; d=nsub(E,l)
        if not(E<=3*b and l+5<=c and E<d*d): continue
        if not((10*d<3*l) if a>=12 else ((a-4)*d<l)): continue
        k=[]
        if Rz.corr715(a,b,E,r,d,l): k.append('corr715')
        if range1030(a,b,E,d): k.append('range1030')
        if shortWidth1034(a,b,E,d): k.append('shortW')
        if E%a==0 or E%b==0: k.append('div')
        if closed_by_model(a,b,c,r,E,d): k.append('model')
        if region1086(a,b,E,d,r,c): k.append('region')
        key=tuple(k[:1]) if k else ('NONE',)
        cnt[(a,key)]+=1
        if not k and len(ex[a])<4: ex[a].append((b,c,E,d))
for kk,v in sorted(cnt.items()): print(kk,v)
print(dict(ex))
