"""Integer replay of G10--G12. No Lean or giant actual tensor rank claim."""
from random import Random
from collections import Counter
from math import ceil
rng=Random(20261215)
def reserve(t,h):
    if h<t: return {h}
    k=(t+1)//2-1
    M=t//6
    for m in range(1,M+1):
        lo=m*k+m*(m-1)//2
        hi=m*(t-1)-m*(m-1)//2
        if lo<=h<=hi:
            inc=h-lo
            q,r=divmod(inc,m)
            I={k+i+q+(i>=m-r) for i in range(m)}
            assert len(I)==m and max(I)<t and sum(I)==h
            return I
    raise AssertionError((t,h))
def complete(J):
    p=0
    for w in J:
        assert w<=p+1,(J,w,p)
        p+=w
    return p
def subset(J,h):
    assert 0<=h<=sum(J)
    # Complete subset sums imply greedy descending succeeds.
    out=[]
    for w in reversed(J):
        if w<=h:out.append(w);h-=w
    assert h==0
    return out
def sizes(a,b,c):
    L=a+b-2;R=(a*b*c+L+c-1)//(L+c);E=a*b-R
    return L,R,E
def route(a,b,c,t,d,full=False,certificate=False):
    L,R,E=sizes(a,b,c);f=t*(L-t+1)
    assert E==f+d and d==4 and t>=128
    assert 2*t<a and L>=4*t and R>=L+1
    h=d//2;T=t*(t-1)//2;n=t*c-R;sig=R*L-c*E
    assert 0<=sig<L+c
    I=reserve(t,h);J=sorted(set(range(1,t))-I);assert sum(J)==T-h
    if n<=0:return ("prefix",0,0)
    u,q=divmod(n,t-1);eta=int(q>0);s=t-q
    v=c-u-eta;D=(t-1)*(L-t)+d;Ds=q*(L-2*t+q+1)+d if eta else 0;Ts=s*(s-1)//2 if eta else 0
    assert u>=6 and v>=2
    assert u*D+Ds==2*(v*(T-h)+Ts)-sig
    # targets 0..u-1 singletons, u special (if eta); t groups u+eta..c-1
    odd=list(range(u)) if D%2 else []
    if Ds%2:odd.append(u)
    pairs=[odd[i:i+2] for i in range(0,len(odd)-1,2)]
    unmatched=odd[-1] if len(odd)%2 else None
    paired=set(sum(pairs,[]));B0=len(pairs)
    H=[(D-(i in paired)+(i==unmatched))//2 for i in range(u)]
    Hs=(Ds-(u in paired)+(u==unmatched))//2 if eta else 0
    assert all(2*H[i]+(i in paired)-(i==unmatched)==D for i in range(u))
    assert 2*Hs+(u in paired)-(u==unmatched)==Ds
    assert u*D+Ds+int(unmatched is not None)<=2*(v*(T-h)+Ts)
    l=(t+q+1)//2 if eta else 0
    K=[w for w in J if w<l];P=sum(K)
    p=2*((Hs+2*P-1)//(2*P)) if eta else 0
    assert v-B0-p>=2*u,(a,b,c,t,d,u,q,v,B0,p)
    for ss,DD,ell in [(1,D,t)]+([(s,Ds,l)] if eta else []):
        A=a-ss;BB=b-ss
        assert A>=2*ell and d*2<=ell*(ell-1)
        # exact rational cross-multiplication on rank gate, normalized bridge gate
        for r in range(2,min(2*ell,A)+1):
            delta=max(2*ell-r,0)**2//4
            den=ell*(ell-1)
            assert (A-r)*(BB-r)*den >= (DD+1)*delta
            assert ((A-r)*(BB-r)-(r==2))*den >= (DD-1)*delta
        assert R-ss-1>=A+BB-1
    if not full:return ("mixed",q,B0)
    # Construct entire allocation with forward t cycle, count every edge and check cleanliness.
    off=u+eta
    asg={}
    for j in range(v):
        for w in I:asg[(off+j,w)]=(off+(j+1)%v,)
    for j,pr in enumerate(pairs):
        asg[(off+j,1)]=tuple(pr)
        target=pairs[(j+1)%B0][0]
        assert target<u
        H[target]-=sum(J)-1
        for w in J:
            if w!=1:asg[(off+j,w)]=(target,)
    if eta:
        H[1]-=Ts
        for w in range(1,s):asg[(u,w)]=(1,)
        rem=Hs
        for j in range(B0,B0+p,2):
            take=subset(sorted(K+K),min(2*P,rem));rem-=sum(take)
            used=set()
            for w in take:
                jj=j+(w in used);used.add(w)
                asg[(off+jj,w)]=(u,)
        assert rem==0
    assert min(H)>=0
    rem=sorted(((w,off+j) for j in range(v) for w in J if (off+j,w) not in asg),reverse=True)
    H.append(sum(w for w,j in rem)-sum(H))
    assert H[-1]>=0
    for w,j in rem:
        k=next((k for k,h in enumerate(H) if h>=w),None)
        assert k is not None
        H[k]-=w
        if k<u:asg[(j,w)]=(k,)
    assert not any(H)
    counts=Counter();ordinary=[set() for _ in range(c)];bridges=[]
    for (j,w),targets in asg.items():
        assert j not in targets
        if len(targets)==1:
            k=targets[0];counts[k]+=2*w;ordinary[k].add(j)
        else:
            assert len(targets)==2 and w==1
            x,y=targets;bridges.append((j,x,y));counts[x]+=1;counts[y]+=1
    for j,x,y in bridges:
        assert j not in ordinary[x] and j not in ordinary[y]
        assert x not in ordinary[y] and y not in ordinary[x]
    for k in range(c):
        dem=D if k<u else Ds if eta and k==u else d
        assert counts[k]==dem+(k==unmatched)
    if certificate:return ([1]*u+([s]*eta)+[t]*v,asg)
    return ("mixed",q,B0)
