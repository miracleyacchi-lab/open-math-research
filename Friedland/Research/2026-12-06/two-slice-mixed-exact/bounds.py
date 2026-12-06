from math import gcd,lcm
from collections import Counter
from itertools import permutations

def c1(u,v,r,L):
    return max(0,max(0,u-L)*max(0,v-L)-(r-L))

def c2(u,v,r,L):
    D=u*v-r;S=u+v-2
    if L==0:return 2*D
    if L==1:return D+max(0,D-S)
    if L<=u:return max(0,2*D-L*S)
    a=max(0,2*u-L);b=max(0,v-L)
    return max(0,a*b-(1 if a==1 else 2)*(r-L))

def balanced(f,u,v,r,L,b):
    if b==0:return 0 if L==0 else 10**30
    a,s=divmod(L,b)
    return (b-s)*f(u,v,r,a)+(s*f(u,v,r,a+1) if s else 0)

def best_axis(u,v,n,r):
    u,v=sorted((u,v));b=n//2
    if n%2==0:return balanced(c2,u,v,r,r,b)
    return min(c1(u,v,r,j)+balanced(c2,u,v,r,r-j,b) for j in range(min(u,r)+1))

def one_axis(u,v,n,r):
    u,v=sorted((u,v));return balanced(c1,u,v,r,r,n)

def scan():
    C=Counter();examples=[];perfect=[]
    for u in range(5,21):
      for v in range(u,51):
       for n in range(v,min(100,(u-1)*(v-1))+1):
        s=u+v+n-2;r=(u*v*n+s-1)//s
        axes=((u,v,n),(u,n,v),(v,n,u))
        old=min(one_axis(*a,r) for a in axes)
        new=min(best_axis(*a,r) for a in axes)
        G=lcm(gcd(r,u),gcd(r,v),gcd(r,n))
        assert new<=old
        C['formats']+=1;C['old_raw_full']+=old==0;C['new_raw_full']+=new==0
        C['old_rounded_full']+=old<G;C['new_rounded_full']+=new<G
        C['strict_raw_improvement']+=new<old
        C['raw_additional']+=new==0 and old>0
        C['rounded_additional']+=new<G<=old
        if r>=2*n:
            C['q_ge_2']+=1;C['q_ge_2_new_raw_full']+=new==0;C['q_ge_2_old_raw_full']+=old==0
            C['q_ge_2_new_rounded_full']+=new<G;C['q_ge_2_old_rounded_full']+=old<G
            if new==0 and old>0 and len(examples)<12:examples.append((u,v,n,r,old,new,G))
            if r*s==u*v*n and new==0 and old>0 and len(perfect)<12:perfect.append((u,v,n,r,old,new,G))
    print(dict(C));print('q>=2 examples',examples);print('perfect examples',perfect)

def checks():
    cc=Counter()
    for u in range(2,12):
      for v in range(u,20):
        for r in range(1,u*v+1):
            f=[c2(u,v,r,L) for L in range(r+1)]
            g=[c1(u,v,r,L) for L in range(r+1)]
            assert all(0<=x-y for x,y in zip(f,f[1:]))
            assert all(f[i-1]+f[i+1]>=2*f[i] for i in range(1,r))
            assert all(g[i-1]+g[i+1]>=2*g[i] for i in range(1,r))
            cc['convex_sequences']+=1
            for L in range(r+1):
                if L<=12:
                    for i in range(L+1):assert f[L]<=g[i]+g[L-i];cc['merge_checks']+=1
    for u in range(2,7):
      for v in range(u,9):
        for r in range(1,u*v+1):
          for n in range(2,8):
            dp=[[10**9]*(r+1) for _ in range(n+1)];dp[0][0]=0
            for i in range(1,n+1):
                for j in range(r+1):
                    dp[i][j]=min(dp[i-1][j-k]+c1(u,v,r,k) for k in range(j+1))
                    if i>=2:dp[i][j]=min(dp[i][j],min(dp[i-2][j-k]+c2(u,v,r,k) for k in range(j+1)))
            assert dp[n][r]==best_axis(u,v,n,r);cc['exact_DP']+=1
    for u in range(5,102,2):
      for s in range(2,150):
        v=u+2*s;n=2*s+2;r=u*(s+1)
        assert r*(u+v+n-2)==u*v*n and best_axis(u,v,n,r)==0
        assert max(u,v,n)<=(min(u,n)-1)*(max(u,n)-1)
        cc['unbounded_family_checks']+=1
    print(dict(cc))
if __name__=='__main__':checks();scan()
