"""Arithmetic comparisons for the balanced-indicator bound; no novelty or coverage claim."""
from explore import local, old
from collections import Counter
from math import gcd,lcm

def scan():
    C=Counter();examples=[]
    for u in range(5,31):
      for v in range(u,251):
       S=u+v-2
       for d in range(2,v-1):
        D=S+d;r=u*v-D
        if r*d%D:continue
        t=r*d//D;n=r-t
        if not v<=n<=(u-1)*(v-1):continue
        assert 0<t<n and r*(n+S)==u*v*n
        g=gcd(d,D);L,K=D//g,d//g
        if not u<L<=v or K==1:continue
        c=min(u-3,v-d-1);f=d+c+1
        if f==v or c*(D//d)>=D%d:continue
        C['eligible_beyond_old_graph_condition']+=1
        if local(u,v,d,L,K)==L*d:
            C['new_full_local']+=1
            B=old(u,v,d,r,t);G=lcm(gcd(r,u),gcd(r,v),gcd(r,n))
            if B>=G:
                C['beyond_both_selected_conditions']+=1
                if len(examples)<8:examples.append((u,v,n,r,d,L,K,B,G))
    print('perfect comparison',dict(C),flush=True)
    print('examples',examples,flush=True)

def family():
    for u in range(5,10001):
        d=3*u*(u-2);f=(3*u+1)*(u-2);v=2*f;S=u+v-2;D=S+d
        r=(2*u-3)*f;t=(2*u-3)*u*(u-2);n=r-t
        L,K=3*u+1,u
        assert D==3*f and n==(2*u-3)*(2*u+1)*(u-2)
        assert 4<=u<=v<=n<=(u-1)*(v-1) and 0<t<n and 2<=d<=v-2
        assert r==u*v-D and r*d==t*D and r*(n+S)==u*v*n
        assert r%L==t%K==0 and r//L==t//K==(2*u-3)*(u-2)
        assert local(u,v,d,L,K)==L*d
        assert (u-3)*(D//d)<D%d and f<v
        p=(u-1)//3;q=3*p+1
        assert q<=u<q+3 and p*D<q*d and 3*d<D
        B=(r-3*t)*(q*d-p*D)
        assert B>r>=lcm(gcd(r,u),gcd(r,v),gcd(r,n))
    print('symbolic family arithmetic u=5..10000 PASS (9996)',flush=True)

if __name__=='__main__':scan();family()
