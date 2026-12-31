import sys
sys.path.insert(0,'/home/claude/results'); sys.path.insert(0,'/home/claude/u2work/deliver8/tools')
import census_after1326 as C
import residual_after1328 as Rz
import collections
lo,hi=int(sys.argv[1]),int(sys.argv[2])
cnt=collections.Counter(); ex=[]
for a in range(int(sys.argv[3]),int(sys.argv[4])):
    for b in range(max(a,lo),hi):
        for c,r in C.right_ends(a,b):
            if not C.residual(a,b,c,r): continue
            E=a*b-r; L=a+b-2; d=E-L; h=r-c
            central = (a<=8 and b>=41 and L+5<=c and c+6<=2*L)
            if central: cnt[(a,"central")]+=1; continue
            if C.closed_by_model(a,b,c,r,E,d): continue
            if (b-a+2<=d<b and d>0 and Rz.native(b,d,E,h,r)) or Rz.chart_ok(a,b,c,r,E,d): continue
            if Rz.hits(a,b,c,r,E,d): continue
            if Rz.usableZ(a,b,c,E,r,d,L) or Rz.wide1161(a,b,c,E,d,L) or Rz.corr715(a,b,E,r,d,L): continue
            if not Rz.hard(a,b,c,r): continue
            cnt[(a,'other')]+=1
            if len(ex)<30: ex.append((a,b,c,E,d))
print(sorted(cnt.items())); print(ex)
