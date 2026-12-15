from random import Random
from collections import Counter
from even_reference import reserve,complete,subset,sizes
rng=Random(2026121502)
def route(a,b,c,t,d,full=False):
    L,R,E=sizes(a,b,c);f=t*(L-t+1);h=(d-1)//2
    assert E==f+d and t>=128 and d%2==1 and 7<=d<=2*(t*t//16)
    assert 2*t<a and 2*(L-4*t)>=t-1 and R>=L+1
    T=t*(t-1)//2;n=t*c-R;sig=R*L-c*E
    I=reserve(t,h);J=sorted(set(range(1,t))-I);complete(J)
    if n<=0:return ("prefix",0,0,0,0)
    u,q=divmod(n,t-1);eta=int(q>0);s=t-q;v=c-u-eta
    D=(t-1)*(L-t)+d;Ds=q*(L-2*t+q+1)+d if eta else 0;Ts=s*(s-1)//2 if eta else 0
    assert u>=10 and v>=2 and 0<=sig<L+c
    assert u*D+Ds+v==2*(v*(T-h)+Ts)-sig
    off=u+eta
    odd=list(range(u)) if D%2 else []
    if Ds%2:odd.append(u)
    smallpairs=[tuple(odd[i:i+2]) for i in range(0,len(odd)-1,2)]
    remsmall=odd[-1] if len(odd)%2 else None
    mixed=remsmall is not None and v%2
    Bs=len(smallpairs)+int(mixed)
    Ht=off+Bs if mixed else None
    if mixed:smallpairs.append((remsmall,Ht))
    unmatched=remsmall if remsmall is not None and not mixed else None
    remainingt=v-int(mixed);Bt=(remainingt+1)//2
    assert Bs+Bt<=(v+u+2)/2
    paired=set(k for pr in smallpairs for k in pr)
    H=[(D-(i in paired)+(i==unmatched))//2 for i in range(u)]
    Hs=(Ds-(u in paired)+(u==unmatched))//2 if eta else 0
    assert all(2*H[i]+(i in paired)-(i==unmatched)==D for i in range(u))
    assert 2*Hs+(u in paired)-(u==unmatched)==Ds
    l=(t+q+1)//2 if eta else 0
    K=[w for w in J if w<l];P=complete(K)
    p=(Hs+P-1)//P if eta else 0
    assert v-Bs-Bt-int(mixed)-p>=u,(a,b,c,t,d,u,q,v,Bs,Bt,p)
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
        put(off+j,1,pr)
        for w in J:
            if w!=1:put(off+j,w,(z,))
        H[z]-=sum(J)-1
    if eta:
        for w in range(1,s):put(u,w,(1,))
        H[1]-=Ts
    tlist=[j for j in range(off,c) if j!=Ht]
    unt=tlist.pop() if len(tlist)%2 else None
    k=len(tlist)//2;tslots=list(zip(tlist[:k],tlist[k:]))
    if unt is not None:tslots.append((unt,))
    assert len(tslots)==Bt
    others=[j for j in range(off+Bs,c) if j!=Ht]
    Bdonors=others[:Bt]
    def prev(k):return off+(k-off-1)%v
    bans=[set(pr)|{prev(k) for k in pr} for pr in tslots]
    for pr in tslots:
        if len(pr)==2:assert prev(pr[0])!=pr[1] and prev(pr[1])!=pr[0]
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
    for j,pr in zip(assigned,tslots):put(j,1,pr)
    if eta:
        rem=Hs
        for j in others[Bt:Bt+p]:
            take=subset(K,min(P,rem));rem-=sum(take)
            for w in take:put(j,w,(u,))
        assert rem==0
    assert min(H)>=0
    rest=sorted(((w,j) for j in range(off,c) for w in J if (j,w) not in asg),reverse=True)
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
            assert len(pr)==2 and w==1
            x,y=pr;ncounts[x]+=1;ncounts[y]+=1;bridges.append((j,x,y))
    for j,x,y in bridges:
        assert j not in ordinary[x] and j not in ordinary[y]
        assert x not in ordinary[y] and y not in ordinary[x],(j,x,y)
    for k in range(c):
        dem=D if k<u else Ds if eta and k==u else d
        assert ncounts[k]==dem+int(k==unmatched or k==unt)
    return ("mixed",q,int(mixed),int(unmatched is not None),remainingt%2)
def main():
    stats=Counter();examples={};samples={}
    for _ in range(30000):
        t=rng.randint(128,280)
        a=rng.randint(2*t+1,5*t+10);b=rng.randint(a,7*t+20);L=a+b-2
        d=2*rng.randint(3,t*t//16-1)+1
        E=t*(L-t+1)+d
        lo=max(b+1,a*b*L//(E+1)-L+1);hi=min((a-1)*(b-1)-1,a*b*L//E-L)
        if lo>hi:continue
        c=rng.randint(lo,hi)
        typ,q,m,us,ut=route(a,b,c,t,d)
        stats[typ]+=1
        if typ=='mixed':
            stats['nondivisible']+=int(q>0);stats['mixed_bridge']+=m;stats['unmatched_small']+=us;stats['unmatched_t']+=ut
            key=(m,us,ut)
            if key not in samples:samples[key]=[]
            if len(samples[key])<6 and c*t<400000:samples[key].append((a,b,c,t,d))
            if key not in examples or c*t<examples[key][2]*examples[key][3]:examples[key]=(a,b,c,t,d)
    print('actual band arithmetic:',dict(stats),flush=True)
    count=0
    for key,ls in samples.items():
        for v in ls:route(*v,full=True);count+=1
        print('full assignment type',key,'tested',len(ls),flush=True)
    print('full star assignments, all bridge cleanliness:',count,flush=True)
    print('examples:',examples,flush=True)
    assert len(samples)==4 and all(samples.values())
if __name__=='__main__':main()
