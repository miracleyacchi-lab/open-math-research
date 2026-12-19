"""Arithmetic-only catalogue of attainable parity-intervals; the cover
does not assert capacity for the mask selected from an arbitrary cell."""
from collections import Counter
from math import gcd,isqrt
from pathlib import Path
import hashlib,sys
src=Path(sys.argv[1]); assert hashlib.sha256(src.read_bytes()).hexdigest() == '854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5'
bounds={}; cells=Counter(); totals=Counter()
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
   assert A+B+D==N and a*C+N*r>=0
   def U(s): return A*((s-2*r)//a)+B*((s-r)//a)-(N*s//a)-D*(2*r//a)+2*N*r//a
   def md(s):
    x=(s-2*r)//a-(s-3*r)//a; y=(s-r)//a-(s-2*r)//a
    return (m+x,dd+x+y)
   cuts=sorted({0,a,r,2*r%a,3*r%a,a-r})
   h=gcd(a,r)
   ends=[(l,u-h) for l,u in zip(cuts,cuts[1:])]
   lam=(min(md(l)[0]*md(l)[1]-U(l) for l,u in ends)-min(U(u) for l,u in ends))//2
   totals['shapes']+=1; totals['cells']+=len(ends)
   cells[len(ends)]+=1
   for l,u in ends:
    M,d=md(l); assert md(l)==md(u)
    K0=k+(l-r)//a; K1=k-(l+r)//a
    assert K0==k+(u-r)//a and K1==k-(u+r)//a
    force=int(min(K0,K1)<=d); choose=int(bool(force and K0<=d))
    q0=min(d,M-d-1); Y0,Y1=U(u)+lam,U(l)+lam
    assert 0<=Y0<=Y1<=M*d
    for par in (0,1):
     yl=Y0+(par-Y0)%2; yh=Y1-(Y1-par)%2
     if yl>yh:continue
     q=q0-int(q0==d-1 and par==1)
     key=M,d,q,force,choose,par
     x,y=bounds.get(key,(yl,yh)); bounds[key]=min(x,yl),max(y,yh)
print(dict(totals),dict(cells))
dist=Counter(); certified={}
for key,(lo,hi) in bounds.items():
 M,d,q,f,choose,par=key; k=M-q; fC=min(f,d); fT=min(f,q); D=d-fC; Q=q-fT
 A=k-d+1; B=d-q+1; shift=choose*(fC*(k+d-1)+fT*(d+q-1))
 iv=[]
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
print(len(certified),sum(n*c for n,c in dist.items()),sorted(dist.items()))
assert len(certified)==2489 and sum(n*c for n,c in dist.items())==2606 and totals["cells"]==135550
if len(sys.argv)>2:
    import json
    with open(sys.argv[2],'w') as f:
        json.dump([(key,*certified[key]) for key in sorted(certified)],f,separators=(',',':'))
