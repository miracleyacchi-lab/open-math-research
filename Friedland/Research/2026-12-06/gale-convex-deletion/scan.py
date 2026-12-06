"""Exact integer bounds; prior proved local rank formulas are dependencies."""
from math import gcd,lcm
from collections import Counter
from functools import lru_cache

def balanced(u,v,d,L,K):
    c=min(u-3,v-d-1); f=d+c+1; A=u-3-c; a,b=divmod(v,f)
    g=(f-b)*min(L,K*(a+1))+b*min(L,K*(a+2))
    h=(f-b)*min(L,(K+1)*a+K)+b*min(L,(K+1)*(a+1)+K)
    return min(L*d,g+K*A,h-L+K*A)

def minres(L,z,m,pos):
    g=gcd(L,m)
    if z%g:return None
    m//=g
    x=0 if m==1 else (-(z//g)*pow(L//g,-1,m))%m
    return m if x==0 and pos else x

def valid(u,v,d,L,K):
    S=u+v-2; r=u*v-S-d
    return 1<=d<=S-2 and 1<=L<=r and 0<=K<=L

def lower(u,v,d,L,K):return max(0,L*d-K*(u+v-2+d))

def roundcap(u,v,d,L,K,B,pre=None):
    S=u+v-2; D=S+d;r=u*v-D;n=L-K;Delta=K*D-L*d;lo=max(0,-Delta)
    assert B>=lo,(u,v,d,L,K,B,lo)
    if B==lo or K==0 or K==L:return lo
    g=lcm(gcd(L,K),gcd(L,r,u),gcd(L,r,v))
    assert lo%g==0
    for x in range(B//g*g,lo,-g):
        e=Delta+x
        a=minres(L,x,n,L>=u); b=minres(L,e,K,L>=3 and L*d>=D)
        if a is None or b is None or a>S-(e+K-1)//K or b>d-(x+n-1)//n:continue
        if pre is not None:
            pa,pb=pre
            if pa is not None and x+a>pa:continue
            if pb is not None and x+b>d+pb:continue
        return x
    return lo

@lru_cache(maxsize=100000)
def basecap(u,v,d,L,K):
    if not valid(u,v,d,L,K):return None
    S=u+v-2;D=S+d;lo=lower(u,v,d,L,K)
    if K==0:return L*d
    if K==1 or 2*K>=L or L<=u:return lo
    a,b=divmod(L,K)
    B=(K-b)*max(0,a*d-D)+b*max(0,(a+1)*d-D)
    if L<=v and 2<=d<=v-2:B=min(B,L*d-balanced(u,v,d,L,K))
    return roundcap(u,v,d,L,K,B)

def chord(a,b,k,n):
    q,r=divmod(b-a,n)
    return a+k*q+max(0,k-(n-r))

DIR3=((1,0,0),(0,1,0),(0,0,1))
DIR5=DIR3+((0,1,1),(-1,1,1))
HARD=((1,0,0),(0,1,0),(0,0,-1))

def shift(p,h,w):return tuple(a+h*b for a,b in zip(p,w))

@lru_cache(maxsize=100000)
def envelope3(u,v,d,L,K):
    p=(d,L,K);B=basecap(u,v,*p)
    if B is None:return None
    lo=lower(u,v,*p)
    if B==lo:return B
    for w in DIR3:
        for i in (1,2):
            A=basecap(u,v,*shift(p,-i,w))
            if A is None:continue
            for j in (1,2):
                C=basecap(u,v,*shift(p,j,w))
                if C is not None:B=min(B,chord(A,C,i,i+j))
    return roundcap(u,v,*p,B)

def improve(u,v,d,L,K,dist=2):
    p=(d,L,K);old=envelope3(u,v,*p);B=old;lo=lower(u,v,*p)
    if B==lo:return old,B,B,B
    for w in DIR5[3:]:
        for i in range(1,dist+1):
            A=basecap(u,v,*shift(p,-i,w))
            if A is None:continue
            for j in range(1,dist+1):
                C=basecap(u,v,*shift(p,j,w))
                if C is not None:B=min(B,chord(A,C,i,i+j))
    B=roundcap(u,v,*p,B);diag=B
    if B==lo:return old,diag,B,B
    for w in HARD:
        for z in HARD:
            if w==z:continue
            for i in range(1,dist+1):
                A=basecap(u,v,*shift(p,i,w))
                if A is None:continue
                for j in range(1,dist+1):
                    Q=shift(p,-j,z);C=basecap(u,v,*Q);R=shift(Q,i,w)
                    if C is not None and valid(u,v,*R):B=min(B,A+C-lower(u,v,*R))
    B=roundcap(u,v,*p,B);rect=B
    if B>lo:
        pa=envelope3(u,v,d,L-1,K-1);pb=envelope3(u,v,d,L-1,K)
        B=roundcap(u,v,*p,B,(pa,pb))
    return old,diag,rect,B

def scan(U=12,V=64):
    C=Counter();examples=[]
    for u in range(4,U+1):
      for v in range(u,V+1):
       S=u+v-2
       for L in range(u+1,v+1):
        for K in range(2,(L-1)//2+1):
         for d in {K*S//(L-K),(K*S+L-K-1)//(L-K)}:
          if not 2<=d<=v-2:continue
          lo=lower(u,v,d,L,K);a,b,c,e=improve(u,v,d,L,K)
          C['candidates']+=1;C['old_full']+=a==lo;C['new_full']+=e==lo
          C['diag_improved']+=b<a;C['rect_improved']+=c<b;C['pre_improved']+=e<c
          C['improved']+=e<a
          if a>lo and e==lo:
            C['added_full']+=1
            if len(examples)<30:examples.append((u,v,d,L,K,a,b,c,e,lo))
    print('local',dict(C),'examples',examples,flush=True)

def perfect(U=30,V=250):
    C=Counter();examples=[]
    for u in range(5,U+1):
      for v in range(u,V+1):
       S=u+v-2
       for d in range(2,v-1):
        D=S+d;r=u*v-D
        if r*d%D:continue
        t=r*d//D;n=r-t
        if not v<=n<=(u-1)*(v-1):continue
        g=gcd(D,d);L,K=D//g,d//g
        if not u<L<=v or K==1:continue
        a,b,c,e=improve(u,v,d,L,K)
        G=lcm(gcd(r,u),gcd(r,v),gcd(r,n));m=r//L
        C['eligible']+=1;C['old_local_full']+=a==0;C['new_local_full']+=e==0
        C['diag_improved']+=b<a;C['rect_improved']+=c<b;C['pre_improved']+=e<c
        C['local_improved']+=e<a;C['old_global_full']+=m*a<G;C['new_global_full']+=m*e<G
        if m*e<G<=m*a:
         C['added_global']+=1
         if len(examples)<40:examples.append((u,v,n,r,d,L,K,a,b,c,e,G,m))
    print('perfect',dict(C),'examples',examples,flush=True)

if __name__=='__main__':scan();perfect()
