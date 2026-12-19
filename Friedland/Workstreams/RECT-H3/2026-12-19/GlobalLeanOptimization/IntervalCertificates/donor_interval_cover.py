"""Arithmetic-only catalogue of attainable parity-intervals; the cover
does not assert capacity for the mask selected from an arbitrary cell."""
from collections import Counter,defaultdict
from math import gcd,isqrt
from pathlib import Path
import runpy,hashlib,sys
src=Path(sys.argv[1]); assert hashlib.sha256(src.read_bytes()).hexdigest() == '854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5'
g=runpy.run_path(str(src)); targets=defaultdict(set); cells=Counter(); totals=Counter()
for a in range(25,48):
 for b in range(a,4*a):
  L=a+b-2; u=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
  for t in range(u+1,L-5):
   E=a*b*L//(2*L+t); j=1
   while j+1<a and (j+1)*(L-j)<=E: j+=1
   if E<=j*L: continue
   c=L+t; R=(a*b*c+L+c-1)//(L+c); m,r=divmod(R,a)
   dd,k,e=2*m-b,b-m,c-2*m; H=int(2*r>=a); N=b+c-2
   A=m+dd+1+H; B=b-1; D=k+e-2-H; C=m*dd-k*e+R-2*m
   M,K,d,v,X=g['graph'](a,b,t); S=[mm*di for mm,di in zip(M,d)]; sig=sum(S)-sum(X)
   assert A+B+D==N and sig==a*C+N*r
   def U(s): return A*((s-2*r)//a)+B*((s-r)//a)-(N*s//a)-D*(2*r//a)+2*N*r//a
   def SS(s):
    x=(s-2*r)//a-(s-3*r)//a; y=(s-r)//a-(s-2*r)//a
    return (m+x)*(dd+x+y)
   old=[]; acc=0
   for i in range(a):
    ri=(i+2)%a; acc+=S[i]-X[ri]-(ri+1)*sig//a+ri*sig//a
    s=(i+3)*r%a; assert acc==U(s) and S[i]==SS(s); old.append(acc)
   h=gcd(a,r); bs=sorted({0,r,2*r%a,3*r%a,a}); ends=[(lo,hi-h) for lo,hi in zip(bs,bs[1:])]
   lo=min(U(hi) for _,hi in ends); hi=min(SS(lo)-U(lo) for lo,_ in ends)
   assert lo==min(old) and hi==min(si-ui for si,ui in zip(S,old))
   lam=(hi-lo)//2; cells[len(ends)]+=1; totals['shapes']+=1; totals['donors']+=a
   for i in range(a):
    Y=old[i]+lam; assert 0<=Y<=S[i]; q=min(d[i],M[i]-d[i]-1)
    if q==d[i]-1 and Y%2:q-=1
    f=int(min(K[(i+2)%a],K[(i+3)%a])<=d[i]); choose=int(bool(f and K[(i+2)%a]<=d[i]))
    targets[M[i],d[i],q,f,choose,Y%2].add(Y)
print(dict(totals),dict(cells))
dist=Counter(); certified={}
for key,ys in targets.items():
 M,d,q,f,choose,par=key; k=M-q; fC=min(f,d); fT=min(f,q); D=d-fC; Q=q-fT
 A=k-d+1; B=d-q+1; shift=choose*(fC*(k+d-1)+fT*(d+q-1))
 lo,hi=min(ys),max(ys); iv=[]
 for h in range(D+1):
  for j in range(Q+1):
   l=shift+h*(A+h-1)+j*(B+j-1)
   if l%2!=par:continue
   u=shift+h*(A+2*D-h-1)+j*(B+2*Q-j-1)
   if u>=lo and l<=hi:iv.append((l,u,h,j))
 iv.sort(); k=0; pos=lo; chosen=[]
 while pos<=hi:
  best=None
  while k<len(iv) and iv[k][0]<=pos:
   if best is None or iv[k][1]>best[1]:best=iv[k]
   k+=1
  assert best is not None and best[1]>=pos, (key,lo,hi,pos)
  chosen.append(best); pos=best[1]+2
 certified[key]=(lo,hi,chosen); dist[len(chosen)]+=1
print(len(certified),sum(map(len,targets.values())),sum(n*c for n,c in dist.items()),sorted(dist.items()))
assert len(certified)==2479 and sum(n*c for n,c in dist.items())==2588
if len(sys.argv)>2:
    import json
    with open(sys.argv[2],'w') as f:
        json.dump([(key,*certified[key]) for key in sorted(certified)],f,separators=(',',':'))
