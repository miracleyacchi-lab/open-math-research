import sys, collections
sys.path.insert(0,'/home/claude/results'); sys.path.insert(0,'/home/claude/u2work/deliver8/tools')
from census_after1326 import *
import residual_after1328 as Rz
exec(open('/tmp/prof.py').read().split("lo,hi=")[0].split("import census_after1326 as C")[1])
cnt=collections.Counter(); ex=collections.defaultdict(list)
for b in range(501,int(sys.argv[1])):
    a=int(sys.argv[2])
    for c,r in right_ends(a,b):
        l=a+b-2; E=a*b-r; d=nsub(E,l)
        if not(E<=3*b and l+5<=c): continue
        if 3*d<l: z='small d'
        elif 8*b<3*E<=8*b+15 and 4*d>5*l: z='border'
        else: continue
        rs=reason(a,b,c,r)
        if rs=='REMAINS':
            h=r-c
            if Rz.usableZ(a,b,c,E,r,d,l): rs='usableZ'
            elif Rz.chart_ok(a,b,c,r,E,d): rs='chart'
            elif not Rz.hard(a,b,c,r): rs='hard'
        cnt[(z,rs)]+=1
        if len(ex[(z,rs)])<3: ex[(z,rs)].append((b,c,E,d))
for k,v in sorted(cnt.items()): print(k,v,ex[k])
