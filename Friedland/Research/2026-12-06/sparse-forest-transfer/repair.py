"""Shared-only path and sparse repair of genuine grouped residual, no fictitious scalars."""
from path_verify import *

def shared_path(n,t,phase=0):
 assert t>=2
 X=np.zeros((n,t),dtype=np.int64)
 for h in range(n):
  i=((h+phase)%n)*(t-1)//n; X[h,i:i+2]=1
 return X

def main():
 allcs=list(cases());cs=allcs[:10]+allcs[10::24];rng=np.random.default_rng(2026120619)
 for p in (1009,1013):
  initial=repair=full=0;miss=[];extra=0;maxextra=0
  for n,u,v,q,t,d in cs:
   B=rng.integers(0,p,(q,n,u-q));C=rng.integers(0,p,(q,n,v-q));Y=rng.integers(0,p,(t,u));Z=rng.integers(0,p,(t,v));E=blocks(B,C,Y,Z,p)
   W=alloc(n,t,d);X=(W>0).astype(int);delta=n*d-rank(matrix(E,X,p),p)
   dense=n*d-rank(matrix(E,rng.integers(1,p,(n,t)),p),p)
   initial+=delta==0
   if delta and t>=2:
    best=delta
    for phase in (0,1,n//2):
     X2=shared_path(n,t,phase);d2=n*d-rank(matrix(E,X2,p),p);best=min(best,d2)
    repair+=best==0
    if best:miss.append((n,u,v,q,t,d,delta,best,dense))
    # Take original interval path; add actual missing coefficient at private rows
    # to an adjacent label, then all missing positions if needed. Greedy first-order
    # rank repair with explicit trial value 1; no claim greedy always works.
    add=0
    while delta>dense:
     M=matrix(E,X,p);K=null(M.T,p);L=null(M,p)
     # K is row-side kernel (in n*d), L col-side (in t*s). Compute local jet.
     bestpos=None;bestr=0
     for h,a in zip(*np.where(X==0)):
      J=K[:,h*d:(h+1)*d]@E[h,a]@L[:,a*E.shape[-1]:(a+1)*E.shape[-1]].T%p
      rj=rank(J,p)
      if rj>bestr:bestpos=(h,a);bestr=rj
      if bestr==delta:break
     if bestpos is None:break
     h,a=bestpos;ok=False
     for w in (1,2,3,5,7):
      X[h,a]=w;new=n*d-rank(matrix(E,X,p),p)
      if new<delta:delta=new;ok=True;add+=1;break
     if not ok:X[h,a]=0;break
    extra+=add;maxextra=max(maxextra,add)
   full+=delta==0
  print('prime',p,'initial',initial,'shared_path_recover',repair,'greedy_full',full,'added_coefficients',extra,'max_added',maxextra,'shared_path_remaining',miss,flush=True)
if __name__=='__main__':main()
