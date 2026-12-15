from random import Random
from collections import Counter
from even_reference import reserve,complete,subset,sizes
rng=Random(2026121518)
def route(a,b,c,t,d,full=False):
    L,R,E=sizes(a,b,c);f=t*(L-t+1);h=0
    assert E==f+d and t>=22 and 1<=d<=t-1
    assert 2*t<a and 2*(L-4*t)>=t-1 and R>=L+1
    T=t*(t-1)//2;n=t*c-R;sig=R*L-c*E
    I=set();J=sorted(set(range(1,t))-I);complete(J)
    if n<=0:return ("prefix",0,0,0,0)
    u,q=divmod(n,t-1);eta=int(q>0);s=t-q;v=c-u-eta
    D=(t-1)*(L-t)+d;Ds=q*(L-2*t+q+1)+d if eta else 0;Ts=s*(s-1)//2 if eta else 0
    assert u>=10 and v>=2 and 0<=sig<L+c
    assert u*D+Ds+v*d==2*(v*(T-h)+Ts)-sig
    off=u+eta
    odd=list(range(u)) if D%2 else []
    if Ds%2:odd.append(u)
    smallpairs=[tuple(odd[i:i+2]) for i in range(0,len(odd)-1,2)]
    remsmall=odd[-1] if len(odd)%2 else None
    mixed=remsmall is not None and v%2 and d%2
    Bs=len(smallpairs)+int(mixed)
    Ht=off+Bs if mixed else None
    if mixed:smallpairs.append((remsmall,Ht))
    unmatched=remsmall if remsmall is not None and not mixed else None
    remainingt=v-int(mixed);Bt=(remainingt+1)//2
    assert Bs+Bt<=(v+u+2)/2
    paired=set(k for pr in smallpairs for k in pr)
    def extra(i):return d if mixed and i==remsmall else int(i in paired)
    H=[(D-extra(i)+(i==unmatched))//2 for i in range(u)]
    Hs=(Ds-extra(u)+(u==unmatched))//2 if eta else 0
    assert all(2*H[i]+extra(i)-(i==unmatched)==D for i in range(u))
    assert 2*Hs+extra(u)-(u==unmatched)==Ds
    l=(t+q+1)//2 if eta else 0
    K=list(range(2,l));P=sum(K)
    p=(Hs+P-1)//P if eta else 0
    M=v-Bs-int(mixed)-p
    assert M>=u+1 and M>=Bt,(a,b,c,t,d,u,q,v,Bs,Bt,p)
    if d==1: assert v-Bs-Bt-int(mixed)-1>=u
    if d==2: assert v-Bs-2>=2*u
    for ss,DD,ell in [(1,D,t)]+([(s,Ds,l)] if eta else []):
        A=a-ss;BB=b-ss;den=ell*(ell-1)
        assert A>=2*ell and 2*d<=den and R-ss-1>=A+BB-1
        for r in (2,3,ell,2*ell-2,2*ell-1,2*ell):
            if r>A:continue
            delta=max(2*ell-r,0)**2//4
            assert (A-r)*(BB-r)*den >= (DD+1)*delta
            assert ((A-r)*(BB-r)-(r==2))*den >= (DD-1)*delta
    if not full:return ("mixed",q,int(mixed),int(unmatched is not None),remainingt%2)
    # Ht above would be successor of last small bridge donor; pick one further.
    if mixed:
        Ht+=1;smallpairs[-1]=(remsmall,Ht)
    asg={}
    def put(j,w,k):
        assert (j,w) not in asg
        assert j not in k
        asg[j,w]=k
    for j in range(v):
        for w in I:put(off+j,w,(off+(j+1)%v,))
    used={1}
    if mixed:
        z=next(i for i in range(u) if i not in used and i!=remsmall);used.add(z)
        for w in J:put(Ht,w,(z,))
        H[z]-=sum(J)
    for j,pr in enumerate(smallpairs):
        z=next(i for i in range(u) if i not in used and i not in pr);used.add(z)
        wt=d if mixed and len(pr)==2 and pr[-1]==Ht else 1
        put(off+j,wt,pr)
        for w in J:
            if w!=wt:put(off+j,w,(z,))
        H[z]-=sum(J)-wt
    if eta:
        for w in range(1,s):put(u,w,(1,))
        H[1]-=Ts
    tlist=[j for j in range(off,c) if j!=Ht]
    unt=tlist.pop() if len(tlist)%2 else None
    k=len(tlist)//2;tslots=list(zip(tlist[:k],tlist[k:]))
    if unt is not None:tslots.append((unt,))
    assert len(tslots)==Bt
    others=[j for j in range(off+Bs,c) if j!=Ht]
    if eta:
        rem=Hs
        for j in others[:p]:
            h=min(P,rem)
            if h==P:take=K
            else:
                use1=(h==1 or h==P-1)
                target=h-int(use1)
                poss={0:()}
                for w in K:
                    poss.update({k+w:val+(w,) for k,val in list(poss.items()) if k+w<=target})
                take=list(poss[target])+([1] if use1 else [])
            rem-=sum(take)
            for w in take:put(j,w,(u,))
        assert rem==0
    Bdonors=others[p:p+Bt]
    def prev(k):return off+(k-off-1)%v
    bans=[set(pr) for pr in tslots]
    # dense Hall matching with a direct swap if the greedy tail is blocked
    avail=set(Bdonors);assigned=[]
    for idx,ban in enumerate(bans):
        got=next((j for j in avail if j not in ban),None)
        if got is not None:
            avail.remove(got);assigned.append(got);continue
        got=next(iter(avail))
        m=next(i for i,j in enumerate(assigned) if j not in ban and got not in bans[i])
        j=assigned[m];assigned[m]=got;assigned.append(j);avail.remove(got)
    assert len(set(assigned))==Bt
    for j,pr in zip(assigned,tslots):put(j,d if len(pr)==2 else (d+1)//2,pr)
    assert min(H)>=0
    rest=sorted(((w,j) for j in range(off,c) for w in J if (j,w) not in asg),reverse=True)
    counts=Counter(w for w,j in rest)
    for w in set(counts):
        assert sum(k*counts[k] for k in range(1,w))>=u*(w-1)
    H.append(sum(w for w,j in rest)-sum(H));assert H[-1]>=0
    for w,j in rest:
        z=next((k for k,h in enumerate(H) if h>=w),None);assert z is not None
        H[z]-=w
        if z<u:put(j,w,(z,))
    assert not any(H)
    ncounts=Counter();ordinary=[set() for _ in range(c)];bridges=[]
    for (j,w),pr in asg.items():
        if len(pr)==1:
            k=pr[0];ncounts[k]+=2*w;ordinary[k].add(j)
        else:
            assert len(pr)==2 and w in (1,d)
            x,y=pr;ncounts[x]+=w;ncounts[y]+=w;bridges.append((j,x,y))
    for j,x,y in bridges:
        assert j not in ordinary[x] and j not in ordinary[y]
        assert x not in ordinary[y] and y not in ordinary[x],(j,x,y)
    for k in range(c):
        dem=D if k<u else Ds if eta and k==u else d
        assert ncounts[k]==dem+int(k==unmatched or (k==unt and d%2))
    return ("mixed",q,int(mixed),int(unmatched is not None),remainingt%2)

def main():
    stats=Counter();samples={}
    for d in (1,2,3,4,5,6,7,15,21,31,63,127):
        for _ in range(8000):
            t=rng.randint(max(22,d+1),max(65,d+1));a=rng.randint(2*t+1,4*t+10);b=rng.randint(a,6*t+20);L=a+b-2
            E=t*(L-t+1)+d
            lo=max(b+1,a*b*L//(E+1)-L+1);hi=min((a-1)*(b-1)-1,a*b*L//E-L)
            if lo>hi:continue
            c=rng.randint(lo,hi)
            typ,q,m,us,ut=route(a,b,c,t,d)
            stats[(d,typ)]+=1
            if typ=='mixed':
                key=(d,m,us,ut)
                if key not in samples and c*t<250000:samples[key]=(a,b,c,t,d)
    print("arithmetic small offsets:",dict(stats),flush=True)
    for key,case in samples.items():route(*case,full=True)
    print("lowest sample t:",min(case[3] for case in samples.values()))
    extra=0; witnesses={}
    for t in range(22,128):
        for d in range(1,t):
            for _ in range(12):
                a=rng.randint(2*t+1,3*t-1); b=rng.randint(a,5*t)
                L=a+b-2;E=t*(L-t+1)+d
                lo=max(b+1,a*b*L//(E+1)-L+1);hi=min((a-1)*(b-1)-1,a*b*L//E-L)
                if lo>hi:continue
                c=rng.randint(lo,hi)
                route(a,b,c,t,d);extra+=1
                if c!=L and t<30 and (t,d) not in witnesses and c*t<100000:
                    witnesses[t,d]=(a,b,c,t,d)
    print("additional arithmetic t=22..127, all offsets sampled, a<3t:",extra)
    for key,case in list(witnesses.items())[:45]:route(*case,full=True)
    print("additional complete allocations:",min(45,len(witnesses)))
    print("example a<3t,c!=L:",next(iter(witnesses.values())))
    print("complete allocations across offset and parity types:",len(samples),flush=True)
    assert all(stats[d,'mixed'] for d in (1,2,3,4,5,6,7,15,21,31,63,127))
if __name__=='__main__':main()
