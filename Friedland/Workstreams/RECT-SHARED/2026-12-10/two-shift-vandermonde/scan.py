from functools import lru_cache

def ceildiv(x,y):return -(-x//y)
def pack(u,p,v,q,H):
 if min(u,p,v,q)==0:return 0
 h,t=divmod(min(p,H*u),u)
 return (u-t)*min(v,h*q)+t*min(v,(h+1)*q)
@lru_cache(None)
def old(u,p,v,q,H):
 if min(u,p,v,q)==0:return 0
 z=max(pack(u,p,v,q,H),pack(q,v,p,u,H));mx=min(u*v,p*q)
 if z==mx:return z
 k,n=H*u-p,H*q-v
 if 0<=k<u and 0<=n<q:return max(z,p*q-u*n+old(k,u,q,n,H))
 return z
@lru_cache(None)
def new(u,p,v,q,H):
 if min(u,p,v,q)==0:return 0
 z=max(pack(u,p,v,q,H),pack(q,v,p,u,H));mx=min(u*v,p*q)
 # bounds via simultaneous tall/wide or stack fullness
 if z==mx:return z
 if (p>=u and q>=v) or (p<=u and q<=v):return mx
 if p>=H*u:return u*min(v,H*q)
 if v>=H*q:return q*min(p,H*u)
 if u>=H*p:return p*min(q,H*v)
 if q>=H*v:return v*min(u,H*p)
 # reflection from the output-side constraint, also its transpose
 def refl(u,p,v,q):
  k,n=H*u-p,H*q-v
  if k>=0 and n>=0 and k+n<u+q:
   return p*q-u*n+new(k,u,q,n,H)
  return 0
 z=max(z,refl(u,p,v,q),refl(p,u,q,v),refl(v,q,u,p),refl(q,v,p,u))
 assert z<=mx,(u,p,v,q,H,z,mx)
 return z

def gates(b,c):
 r=ceildiv(3*b*c,b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r
 H0=ceildiv(p,u);h,t=divmod(p,u);d=(u-t)*max(0,v-h*q)+t*max(0,v-(h+1)*q)
 A=(H0+2)*u<=r and d<=r
 H=ceildiv(v,q)
 B=(H+2)*u<=r and u*v-old(u,p,v,q,H)<=r
 C=(H+2)*u<=r and u*v-new(u,p,v,q,H)<=r
 # also smaller H, exact right surjective
 H1=min(v//q,r//u-2)
 D=H1>=1 and u*v-min(p,H1*u)*q<=r
 return r,p,q,u,v,H,A,B,C,D
if __name__=='__main__':
 counts=[0]*8;examples=[];perf=[]
 for b in range(5,301):
  for c in range(b+1,2*b-2):
   r,p,q,u,v,H,A,B,C,D=gates(b,c)
   oldg=A or B or u*v<=r; newg=oldg or C or D
   counts[0]+=1;counts[1]+=oldg;counts[2]+=newg;counts[3]+=C and not oldg;counts[4]+=D and not (C or oldg)
   if newg and not oldg:
    if len(examples)<20:examples.append((b,c,r,p,q,u,v,H,A,B,C,D,old(u,p,v,q,H),new(u,p,v,q,H)))
    if r*(b+c+1)==3*b*c:perf.append((b,c,r,p,q,u,v,H))
 print(counts,examples,'perfect additions',len(perf),perf[:30])
