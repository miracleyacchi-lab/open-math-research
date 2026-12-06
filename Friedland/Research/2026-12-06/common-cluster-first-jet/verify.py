"""Exact finite field checks of common-cluster two-axis first-jet limit, and literal grouped regularized matrices. Python numpy numba."""
import numpy as np
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "grouped-remainder-routing"))
from audit import rank,null
from math import gcd,lcm

def params(n,u,v,q,t):
 U,V=u-q,v-q
 return U,V,max(0,U*V-q*q-q*(n-2)-t)

def test(n,u,v,q,t,m,p,rng):
 U,V,d=params(n,u,v,q,t)
 assert U>=q+1 and V>=q+1 and 2<=m<=min(n,U+V-2*q) and t>=1
 assert d>0 and n-m!=1
 # coordinate subspaces P_B, P_C and extra mark y,z
 I=np.eye(U,dtype=np.int64);J=np.eye(V,dtype=np.int64); y=I[q];z=J[q]
 a=min(m-2,U-q-1);b=m-2-a;assert b<=V-q-1
 # use generic scalar patterns with no collisions
 S=np.array([rng.choice(np.arange(1,p),m,replace=False) for _ in range(q)])
 T=np.array([rng.choice(np.arange(1,p),m,replace=False) for _ in range(q)])
 wb=rng.integers(0,p,(q,m,a));wc=rng.integers(0,p,(q,m,b))
 W0=[np.outer(I[i],J[j]).ravel() for i in range(q) for j in range(q)]
 for j in range(q):
  W0 += [np.outer(I[k],J[j]).ravel() for k in range(q+1,q+1+a)]
  W0 += [np.outer(I[j],J[k]).ravel() for k in range(q+1,q+1+b)]
 # common free probes are actual outside group products and outside marks
 B=rng.integers(0,p,(q,n,U));C=rng.integers(0,p,(q,n,V))
 Y=rng.integers(0,p,(t,U));Z=rng.integers(0,p,(t,V));Y[0]=y;Z[0]=z
 W0 += [np.outer(B[j,i],C[j,i]).ravel() for j in range(q) for i in range(m,n)]
 W0 += [np.outer(Y[i],Z[i]).ravel() for i in range(t)]
 K=null(np.array(W0),p).reshape(-1,U,V);assert len(K)==d
 E=np.column_stack((K@z,y@K))%p;F=np.column_stack(((K@z)[:,:q],(y@K)[:,:q]))%p
 # exact maximum via row-slot assignment of individual functionals
 A=min(d,U+V-2);G=min((m-1)*d,2*q);goal=A+G
 assert rank(E,p)==A
 sigma=np.zeros((m,2*q),np.int64)
 for j in range(G):sigma[1+j//d,j]=1
 Max=np.vstack([np.column_stack((E,F*sigma[h])) for h in range(m)])%p
 assert rank(Max,p)==goal
 # generic scalar patterns should attain same maximum; one negative sample may be unlucky
 Q=np.vstack([np.column_stack((E,F*np.r_[S[:,h],T[:,h]])) for h in range(m)])%p
 assert rank(Q,p)<=goal
 # verify the rowwise first-jet spans exactly W0 via direct normalized differences
 for h in range(m):
  pred=(h-1)%m;cols=[]
  for j in range(q):
   for i in range(m):
    if i in (h,pred):continue
    xb=(wb[j,i]-wb[j,h])*pow(int((S[j,i]-S[j,h])%p),-1,p)-(wb[j,pred]-wb[j,h])*pow(int((S[j,pred]-S[j,h])%p),-1,p)
    xc=(wc[j,i]-wc[j,h])*pow(int((T[j,i]-T[j,h])%p),-1,p)-(wc[j,pred]-wc[j,h])*pow(int((T[j,pred]-T[j,h])%p),-1,p)
    vv=np.zeros((U,V),np.int64);vv[q+1:q+1+a,j]=xb;vv[j,q+1:q+1+b]=xc;cols.append(vv.ravel())
  if cols:assert rank(np.array(cols),p)==q*(m-2)
 # literal regularized matrices with finite inner eps=2 and outside scale=3.
 for h in range(m):
  for j in range(q):
   B[j,h]=S[j,h]*I[j];C[j,h]=T[j,h]*J[j]
   B[j,h,q+1:q+1+a]=2*wb[j,h];C[j,h,q+1:q+1+b]=2*wc[j,h]
 B[:,m:]*=3;C[:,m:]*=3;B%=p;C%=p
 M=[];dims=[]
 for h in range(m):
  i=(h-1)%m
  cols=[np.outer(B[j,k]-B[j,h],C[j,k]-C[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
  cols += [np.outer(B[k,i]-B[k,h],C[j,i]-C[j,h]).ravel() for j in range(q) for k in range(q) if j!=k]
  cols += [np.outer(yy,zz).ravel() for yy,zz in zip(Y,Z)]
  K=null(np.array(cols),p).reshape(-1,U,V);dims.append(len(K));aa=K@z%p;cc=y@K%p
  M.append(np.column_stack((aa,cc,aa@B[:,h].T,cc@C[:,h].T))%p)
 actual=rank(np.vstack(M),p)
 return d,goal,rank(Q,p),sum(dims),actual

def main():
 rng=np.random.default_rng(2026120613);cases=[]
 for q in range(1,5):
  for U in range(q+1,q+8):
   for V in range(U,q+9):
    for m in range(2,min(9,U+V-2*q)+1):
     for n in (m,m+2,m+5):
      t=1+(n>m);d=U*V-q*q-q*(n-2)-t
      if 0<d<=9:cases.append((n,U+q,V+q,q,t,m))
 chosen=[cases[i] for i in np.linspace(0,len(cases)-1,100,dtype=int)]
 # explicitly test largest and middle axis critical cases
 chosen += [(6,6,6,2,2,3),(9,9,9,3,3,3),(9,5,9,2,2,4),(8,5,8,2,1,4),(7,3,7,1,3,3)]
 for p in (10007,10009):
  good=0;full=0;dense=0;literal=0;literal_bad=[]
  for case in chosen:
   n,u,v,q,t,m=case
   d,g,rr,sz,a=test(*case,p,rng);good+=1;full+=g==m*d;dense+=rr==g;literal+=sz==m*d and a>=g
   if sz!=m*d or a<g:literal_bad.append((case,d,g,sz,a))
   print(p,case,'d',d,'limit',g,'dense',rr,'literal_rows',sz,'literal_rank',a,flush=True)
  print('SUMMARY',p,'checks',good,'limit_full',full,'generic_scalar_rank_match',dense,'literal_at_least_bound',literal,'literal_below',literal_bad,flush=True)
if __name__=='__main__':main()
