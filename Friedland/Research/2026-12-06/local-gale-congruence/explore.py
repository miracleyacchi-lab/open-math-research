from math import gcd,lcm

def balanced(u,v,d,L,K,c=None):
    if c is None:c=min(u-3,v-d-1)
    f=d+c+1;A=u-3-c
    a,b=divmod(v,f)
    g=(f-b)*min(L,K*(a+1))+b*min(L,K*(a+2))
    h=(f-b)*min(L,(K+1)*a+K)+b*min(L,(K+1)*(a+1)+K)
    return min(L*d,g+K*A,h-L+K*A)

def residue_ok(a,z,mod,upper,positive=True):
    if upper<int(positive):return False
    g=gcd(a,mod)
    if z%g:return False
    m=mod//g
    x=0 if m==1 else (-(z//g)*pow(a//g,-1,m))%m
    if x==0 and positive:x=m
    return x<=upper

def round_local(u,v,d,L,K,cap,dual=True):
    S=u+v-2;D=S+d;r=u*v-D;n=L-K;delta0=max(0,L*d-K*D);Delta=K*D-L*d
    assert 1<=K<L<=r and cap>=delta0
    g=lcm(gcd(L,K),gcd(L,r,u),gcd(L,r,v))
    cap=cap//g*g
    for x in range(cap,delta0,-g):
        e=Delta+x
        if residue_ok(L,x,n,S-(e+K-1)//K,L>=u) and (not dual or residue_ok(L,e,K,d-(x+n-1)//n,L>=3 and L*d>=D)):return x
    return delta0

def eval_local(u,v,d,L,K):
    S=u+v-2;D=S+d
    return min(L*d,K*D) if L<=u else balanced(u,v,d,L,K)

if __name__=='__main__':
 from collections import Counter
 C=Counter();ex=[];dual=[]
 for u in range(4,13):
  for v in range(u,65):
   S=u+v-2
   for L in range(u+1,v+1):
    for K in range(2,(L-1)//2+1):
     dm=K*S//(L-K);dp=(K*S+L-K-1)//(L-K)
     for d in {dm,dp}:
      if not 2<=d<=v-2:continue
      D=S+d;r=u*v-D;cap=L*d-balanced(u,v,d,L,K);base=max(0,L*d-K*D)
      C['local']+=1
      if cap<=base:continue
      C['positive_excess']+=1
      a=round_local(u,v,d,L,K,cap);b=round_local(u,v,d,L,K,cap,False)
      if a<cap:C['improve']+=1
      if a==base:
       C['full']+=1
       if len(ex)<20:ex.append((u,v,d,L,K,cap,base))
      if a<b:
       C['dual_improve']+=1
       if a==base:C['dual_full']+=1
       if len(dual)<20:dual.append((u,v,d,L,K,cap,base,b,a))
 print(C,ex,dual)
