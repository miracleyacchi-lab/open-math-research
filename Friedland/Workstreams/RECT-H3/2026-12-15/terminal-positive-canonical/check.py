"""Replay exact tail allocations; finite tests support, not replace, the proof."""
from collections import Counter
from random import Random
from itertools import combinations
rng=Random(202612150624)

def choose(weights,goal):
    if goal==0:return set()
    p={0:()}
    for w in weights:
        p.update({x+w:s+(w,) for x,s in list(p.items()) if x+w<=goal})
        if goal in p:return set(p[goal])
    assert goal in p,(weights,goal)
    return set(p[goal])

def match(left,right,bans):
    assert len(left)==len(right)
    free=set(right); out={}
    for i in left:
        x=next((x for x in free if x not in bans[i]),None)
        if x is None:
            x=next(iter(free))
            j=next(j for j,y in out.items() if x not in bans[j] and y not in bans[i])
            out[i]=out[j];out[j]=x
        else:out[i]=x
        free.remove(x)
    return out

def route(a,b,c,t,g,full=False):
    L=a+b-2;R=(a*b*c+L+c-1)//(L+c);E=a*b-R;d=t*(t-1)-g
    assert 4<=a<=b<c<(a-1)*(b-1) and E==t*L-g and d<=L-2*t-1 and t>=21
    assert a>=2*t+1 and R>=L+1
    n=t*c-R;sig=R*L-c*E
    assert n*L==c*g-sig and 0<=sig<L+c
    if n<=0:return ('prefix',)
    u,q=divmod(n,t-1);eta=int(q>0);s=t-q;v=c-u-eta;m=u+eta
    assert c>=L-4*t+4 and n<=c*g//L
    if 4*t<=g<6*t:
        assert u>=3
        k=3
        while k*(k-1)//2-1<t+2:k+=1
        assert k<=(t-3)//2 and k*(k+1)//2<=g//2
        return ('G24',)
    assert 1<=g<4*t and L>=t*t-3*t+2
    if a<3*t:assert c<2*L and n<2*g
    if u and g in (3,4):return ('wide',)
    if not u and a>=3*t:return ('wide',)
    h=d//2;C=t*(t-1)//2-h;e0=d%2;Ts=s*(s-1)//2*eta
    D1=(t-1)*(L-t)+d;Ds=(q*(L-2*t+q+1)+d)*eta
    ds=[D1]*u+([Ds] if eta else [])
    assert sum(ds)+v*e0==2*(v*C+Ts)-sig
    assert v-3-(v+m+1)//2>=m*(t-2)
    for j,D in [(1,D1)]+([(s,Ds)] if eta else []):
        ell=t-j//2;A=a-j;B=b-j;den=ell*(ell-1)
        if u==0 and j==s:B-=t
        assert A>=2*ell and B>=2*ell
        N=R-j-(A*t if u==0 and j==s else 0)
        assert N>=A+B
        for r in range(2,min(A,2*ell)+1):
            delta=(2*ell-r)**2//4
            if r<2*ell:assert ((A-r)*(B-r)-1)*den>=(D+2*den)*delta
    if u==0:
        assert eta and C<=q+1 and Ts<=h
        assert (v-1)*(t-t//2-1)>=(a-s)*t+2
    if not full:return ('tail',min(u,3),bool(q),g if g in (1,2,3,4) else 5,e0)
    tgroups=list(range(m,c));P=tgroups[0] if not u else None;Q=tgroups[1] if not u else None
    def succ(i):return m+(i-m+1)%v
    ag={};supplies={i:set(range(1,(t if i>=m else s if eta and i==u else 1))) for i in range(c)}
    ncounts=Counter();ordsrc=[set() for _ in range(c)];bridges=[];crosssize=Counter()
    def put(i,w,pr):
        assert w in supplies[i] and i not in pr
        supplies[i].remove(w);ag[i,w]=pr
        if len(pr)==1:
            j=pr[0];ncounts[j]+=2*w;ordsrc[j].add(i);crosssize[j,i]+=2*w
        else:
            assert len(pr)==2 and w==1;bridges.append((i,*pr));ncounts.update(pr)
    if u==0:
        for w in choose(range(1,t),h-Ts):put(P,w,(Q,))
        for w in list(supplies[u]):put(u,w,(Q,))
    elif eta:
        for w in list(supplies[u]):put(u,w,(0,))
    regs=[i for i in tgroups if i!=P]
    ineligible={P} if P is not None else set()
    if g in (3,4):
        assert u==0
        left=regs.pop() if len(regs)%2 else None
        if left is not None:
            ineligible.add(left)
            for w in list(supplies[left]-{2}):put(left,w,(succ(left),))
        f=len(regs)//2
        for i,j in zip(regs[:f],regs[f:]):
            assert i!=succ(j) and j!=succ(i)
            for w in list(supplies[i]-{1,2,3}):put(i,w,(succ(i),))
            for w in list(supplies[j]-{1,4}):put(j,w,(succ(j),))
            put(j,4,(succ(i),));put(i,3,(succ(j),))
    else:
        J={1}|choose(range(2,t//2+1),C-1)
        for i in regs:
            for w in list(supplies[i]-J):put(i,w,(succ(i),))
    for j in tgroups:assert ncounts[j]==2*h and len(ordsrc[j])<=2
    odd=[i for i,x in enumerate(ds) if x%2];sp=list(zip(odd[::2],odd[1::2]))
    last=odd[-1] if len(odd)%2 else None
    mixed=last is not None and e0 and v%2
    H=next(j for j in tgroups if j not in (P,Q)) if mixed else None
    if mixed:sp.append((last,H))
    uns=last if last is not None and not mixed else None
    elig={i for i in tgroups if i not in ineligible and i!=H and 1 in supplies[i]}
    for x,y in sp:
        j=next(j for j in elig if y!=H or (j!=H and j not in ordsrc[H]))
        elig.remove(j);put(j,1,(x,y))
    ts=[i for i in tgroups if i!=H] if e0 else []
    unt=ts.pop() if len(ts)%2 else None
    k=len(ts)//2;left=ts[:k];right=ts[k:]
    adj={i:set(ordsrc[i]) for i in ts}
    for i in ts:
        for j in ordsrc[i]:
            if j in adj:adj[j].add(i)
    pairs=list(match(left,right,adj).items())+([(unt,)] if unt is not None else [])
    if pairs:
        bans={i:set(pr)|set().union(*(ordsrc[j] for j in pr)) for i,pr in enumerate(pairs)}
        got=match(list(range(len(pairs))),list(elig)[:len(pairs)],bans)
        for i,j in got.items():put(j,1,pairs[i])
    Hs=[(x+int(i==uns)-sum(i in pr for pr in sp))//2-crosssize[i,u]//2 for i,x in enumerate(ds)]
    # Crosssize preload from intermediate exists only when u>0.
    if u==0:
        assert crosssize[0,0]==0
    assert min(Hs,default=0)>=0
    rest=[(w,i) for i in tgroups for w in supplies[i]]
    assert sum(w==1 for w,i in rest)>=m*(t-2)
    Hs.append(sum(w for w,i in rest)-sum(Hs));assert Hs[-1]==(sig-int(uns is not None or unt is not None))//2
    for w,i in sorted(rest,reverse=True):
        j=next(j for j,z in enumerate(Hs) if z>=w);Hs[j]-=w
        if j<m:put(i,w,(j,))
    assert not any(Hs)
    for i in range(c):
        assert ncounts[i]==(ds[i] if i<m else d)+int(i==uns or i==unt)
    for i,x,y in bridges:
        for j,other in [(x,y),(y,x)]:
            if j>=m:assert i not in ordsrc[j] and other not in ordsrc[j]
    for (i,w),pr in ag.items():
        if eta and pr==(u,) and i!=P:assert w<=t//2
    return ('tail',min(u,3),bool(q),g if g in (1,2,3,4) else 5,e0,bool(mixed),bool(uns),bool(unt))

def main():
    samples={};stats=Counter();witness={}
    for _ in range(30000):
        t=rng.randint(21,75);g=rng.choice([1,2,3,4,rng.randint(5,4*t-1),rng.randint(4*t,6*t-1)])
        a=rng.randint(2*t+1,4*t-1);b=rng.randint(max(a,t*t-7*t),t*t+6*t)
        L=a+b-2;E=t*L-g;d=t*(t-1)-g
        if d>L-2*t-1:continue
        lo=max(b+1,a*b*L//(E+1)-L+1);hi=min((a-1)*(b-1)-1,a*b*L//E-L)
        if lo>hi:continue
        c=rng.randint(lo,hi);typ=route(a,b,c,t,g);stats[typ]+=1
        if typ[0]=='tail' and c*t<180000:
            key=(typ,a<3*t)
            if key not in samples:samples[key]=(a,b,c,t,g)
    full=Counter()
    for x in samples.values():
        typ=route(*x,full=True);full[typ]+=1
        if x[0]<3*x[3]:witness.setdefault(typ[1:4],x)
    print("arithmetic samples",sum(stats.values()),"kinds",dict(Counter({k:sum(v for x,v in stats.items() if x[0]==k) for k in {x[0] for x in stats}})))
    print("full routing",sum(full.values()),"parity types",len(full))
    print("u=0 g=1,2,3,4 full replays",sum(v for k,v in full.items() if k[1]==0 and k[3]!=5))
    print("witnesses",witness)
if __name__=='__main__':main()
