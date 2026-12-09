from gate import params,gates,global_gate
from collections import Counter
from functools import lru_cache
from fractions import Fraction

def cd(a,b):return -(-a//b)
def pack(u,p,v,q,H):
 if min(u,p,v,q)==0:return 0
 h,t=divmod(min(p,H*u),u)
 return (u-t)*min(v,h*q)+t*min(v,(h+1)*q)
@lru_cache(None)
def bridge(u,p,v,q,H):
 if min(u,p,v,q)==0:return 0
 z=max(pack(u,p,v,q,H),pack(q,v,p,u,H))
 if z==min(u*v,p*q):return z
 k,n=H*u-p,H*q-v
 if 0<=k<u and 0<=n<q:return max(z,p*q-u*n+bridge(k,u,q,n,H))
 return z
def prior(b,c):
 r,p,q,u,v,k,l=params(b,c);H=cd(p,u);h,t=divmod(p,u)
 a=(H+2)*u<=r and (u-t)*max(0,v-h*q)+t*max(0,v-(h+1)*q)<=r
 H=cd(v,q);d=(H+2)*u<=r and u*v-bridge(u,p,v,q,H)<=r
 return a or d or u*v<=r

C=Counter();ex=[]
for b in range(5,301):
 for c in range(b+1,2*b-2):
  old,one,row=gates(b,c);g=global_gate(b,c);prev=prior(b,c) or old
  assert not old or g
  C.update(total=1,old_shift=old,new_shift=g,additional_vs_old_shift=g and not old,prior_union=prev,new_union=prev or g,additional_vs_union=g and not prev)
  r,*_=params(b,c)
  if r*(b+c+1)==3*b*c:C.update(perfect=1,perfect_old_union=prev,perfect_new_union=prev or g)
  if g and not prev and len(ex)<12:ex.append((b,c,r))
print('H2 finite comparison',dict(C),'examples beyond previous union',ex)
count=0
for s in range(2,201):
 for b in (200*s*s,200*s*s+1,200*s*s+2,200*s*s+31,10**8,10**8+1):
  assert global_gate(b,b+s),(b,s)
  count+=1
print('fixed gap all-parity arithmetic',count)

def upper(a,s):
 d=a-2;P,tau=divmod((a-1)*d+s,a);g,e=divmod(P,d);q=s-P;K=(a-1)*P+tau;K1=q+(a-1)*e
 Z=[d]*g+([e] if e else [])
 alpha=sum(Fraction((a-1)*z,q+(a-1)*z) for z in Z)
 beta=sum(Fraction(z*(s-z),q+(a-1)*z) for z in Z)
 B=max(a,s+1,(P+1)*(s-d)//(a-tau)+1)
 assert (alpha<=1)==(e==0 or tau*K1>=(a-1)**2*e*(d-e))
 return P,q,Z,alpha,beta,B
cnt=Counter()
for a in range(4,31):
 for s in range(a,301):
  P,q,Z,alpha,beta,B=upper(a,s)
  if alpha<=1:
   for b in (B,B+1,10**6+B):
    c=(a-1)*b-s;r=cd(a*b*c,a+b+c-2);assert r==(a-1)*b-P
    assert sum(cd(z*(c+z),q+(a-1)*z) for z in Z)<=b
    cnt['positive width controls']+=1
   cnt['positive profiles']+=1
  else:
   b=max(B,int(beta/(alpha-1))+1);c=(a-1)*b-s;r=cd(a*b*c,a+b+c-2)
   assert r==(a-1)*b-P and sum(Fraction(z*(c+z),q+(a-1)*z) for z in Z)>b
   cnt['negative profiles']+=1
print('H3 asymptotic architecture controls',dict(cnt))
for a,s in [(4,6),(5,15),(6,9),(7,35),(8,48)]:
 P,q,Z,alpha,beta,B=upper(a,s)
 print('H3 example',a,s,'P',P,'q',q,'deficits',Z,'alpha',alpha,'beta',beta,'seed threshold',B,'impossible after',max(B,int(beta/(alpha-1))+1) if alpha>1 else None)
