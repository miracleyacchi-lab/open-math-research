from gates import states,at
from fractions import Fraction as F
from collections import Counter
import json

def subset(W,target):
    p={0:()}
    for w in W:p.update({k+w:s+(w,) for k,s in list(p.items()) if k+w<=target})
    return p.get(target)
def matching(left,right,bans):
    free=set(right);assigned={}
    for i in left:
        x=next((x for x in free if x not in bans[i]),None)
        if x is None:
            x=next(iter(free));j=next(j for j,y in assigned.items() if x not in bans[j] and y not in bans[i])
            assigned[i]=assigned[j];assigned[j]=x
        else:assigned[i]=x
        free.remove(x)
    return assigned
def replay(t,a,d,n,L,J,mode):
    S=states(t,a,d,n);c=at(S,L,t);b=L+2-a;R=(a*b*c+L+c-1)//(L+c);E=a*b-R
    assert n==t*c-R and E==t*(L-t+1)+d and b<c<(a-1)*(b-1)
    sig=R*L-c*E;u,q=divmod(n,t-1);eta=bool(q);s=t-q;m=u+eta;v=c-m
    h=d//2;T=t*(t-1)//2;C=T-h;Ts=s*(s-1)//2
    D=[(t-1)*(L-t)+d]*u+([q*(L-2*t+q+1)+d] if eta else [])
    direct=mode=='direct';w0=d if direct else d%2
    groups=list(range(m,c));P=groups[0] if not u else None;Q=groups[1] if not u else None
    W={i:set(range(1,t if i>=m else s if eta and i==u else 1)) for i in range(c)}
    allocated={};counts=Counter();ordinary=[set() for i in range(c)];bridges=[]
    def put(i,w,pr):
        assert i not in pr and w in W[i]
        W[i].remove(w);allocated[i,w]=pr
        if len(pr)==1:counts[pr[0]]+=2*w;ordinary[pr[0]].add(i)
        else:counts.update({j:w for j in pr});bridges.append((i,*pr,w))
    def succ(i):return m+(i-m+1)%v
    Atype=[];Btype=[]
    if not direct:
        if not u:
            for w in subset(range(1,t),h-Ts):put(P,w,(Q,))
            for w in list(W[u]):put(u,w,(Q,))
        elif eta:
            for w in list(W[u]):put(u,w,(0,))
        regs=[i for i in groups if i!=P]
        if C==2:
            assert t>=5
            rem=regs.pop() if len(regs)%2 else None
            if rem is not None:
                for w in list(W[rem]-{2}):put(rem,w,(succ(rem),))
            f=len(regs)//2
            for i,j in zip(regs[:f],regs[f:]):
                assert i!=succ(j) and j!=succ(i)
                for w in list(W[i]-{1,2,3}):put(i,w,(succ(i),))
                for w in list(W[j]-{1,4}):put(j,w,(succ(j),))
                put(j,4,(succ(i),));put(i,3,(succ(j),))
        else:
            if mode.startswith('hetero') or mode=='exact':
                JA,JB,f=J
                na= f if isinstance(f,int) else int(F(f)*v)
                Atype=regs[:na];Btype=regs[na:]
                for i in Atype:
                    for w in list(W[i]-set(JA)):put(i,w,(succ(i),))
                for i in Btype:
                    for w in list(W[i]-set(JB)):put(i,w,(succ(i),))
            else:
                Atype=regs;Btype=regs
                for i in regs:
                    for w in list(W[i]-set(J)):put(i,w,(succ(i),))
        assert all(counts[i]==2*h for i in groups)
    odd=[i for i,x in enumerate(D) if x%2];sp=list(zip(odd[::2],odd[1::2]))
    last=odd[-1] if len(odd)%2 else None
    mixed=last is not None and w0%2 and v%2
    H=next(i for i in groups if i not in (P,Q)) if mixed else None
    if mixed:sp.append((last,H))
    uns=last if last is not None and not mixed else None
    paired={i for pair in sp for i in pair}
    Hs=[(x+int(i==uns)-(w0 if mixed and i==last else int(i in paired)))//2-counts[i]//2 for i,x in enumerate(D)]
    assert min(Hs)>=0
    if direct:
        # Clean small slots, at most three preloads per singleton. Choose H after small donors.
        if mixed:
            H=groups[len(sp)+1];sp[-1]=(last,H)
        donors=groups[:len(sp)]
        loads=[]
        for i,(x,y) in zip(donors,sp):
            w=w0 if y==H else 1;put(i,w,(x,y));loads.append((i,set((x,y))))
        if mixed:loads.append((H,{last}))
        if eta:loads.append((u,{z for pr in sp if u in pr for z in pr}))
        loads.sort(key=lambda z:-len(z[1]&set(range(u))))
        used=Counter()
        for i,ban in loads:
            j=next(j for j in range(u) if j not in ban and used[j]<3)
            used[j]+=1;Hs[j]-=sum(W[i]);assert Hs[j]>=0
            for w in list(W[i]):put(i,w,(j,))
        free=[i for i in groups if i not in donors and i!=H]
        if eta:
            K=list(range(2,t-s//2));P0=sum(K);p,r=divmod(Hs[u],P0)
            for i in free[:p]:
                for w in K:put(i,w,(u,))
            if r:
                take=subset([1]+K,r);assert take is not None
                for w in take:put(free[p],w,(u,))
            free=free[p+bool(r):];Hs[u]=0
        ts=[i for i in groups if i!=H];unt=ts.pop() if len(ts)%2 else None
        z=len(ts)//2;pairs=list(zip(ts[:z],ts[z:]))+([(unt,)] if unt is not None else [])
        bans={k:set(pr) for k,pr in enumerate(pairs)}
        for k,i in matching(list(bans),free[:len(pairs)],bans).items():
            pr=pairs[k];put(i,w0 if len(pr)==2 else (w0+1)//2,pr)
    else:
        elig={i for i in groups if i!=P and i!=H and 1 in W[i]}
        for x,y in sp:
            i=next(i for i in elig if y!=H or i not in ordinary[H])
            elig.remove(i);put(i,1,(x,y))
        ts=[i for i in groups if i!=H] if w0 else [];unt=ts.pop() if len(ts)%2 else None
        z=len(ts)//2;adj={i:set(ordinary[i]) for i in ts}
        for i in ts:
            for j in ordinary[i]:
                if j in adj:adj[j].add(i)
        pairs=list(matching(ts[:z],ts[z:],adj).items())+([(unt,)] if unt is not None else [])
        bans={k:set(pr)|set().union(*(ordinary[j] for j in pr)) for k,pr in enumerate(pairs)}
        for k,i in matching(list(bans),list(elig)[:len(pairs)],bans).items():put(i,1,pairs[k])
        if mode in ('long','heterolong','exact'):
            k=t-s//2-1
            K=[w for w in (J[1] if mode in ('heterolong','exact') else J) if 2<=w<=k]
            P0=sum(K);p,r=divmod(Hs[u],P0)
            for i in Btype[:p]:
                for w in K:put(i,w,(u,))
            if r:
                i=Btype[p]
                for w in sorted(K,reverse=True):
                    if w<=r:put(i,w,(u,));r-=w
                for j in groups:
                    if not r:break
                    if 1 in W[j]:put(j,1,(u,));r-=1
                assert r==0
            Hs[u]=0
    # Long/direct intermediate is now inactive. In greedy step omit it from recipient list.
    small=[i for i in range(m) if not (eta and i==u and mode in ('long','heterolong','exact','direct'))]
    bins=[Hs[i] for i in small]
    rest=sorted(((w,i) for i in groups for w in W[i]),reverse=True)
    waste=sum(w for w,i in rest)-sum(bins)
    epsilon=int(uns is not None or (unt is not None and w0%2))
    assert waste==(sig-epsilon)//2 and waste>=0,(t,a,d,n,L,J,mode,waste,sig,epsilon)
    bins.append(waste)
    for w,i in rest:
        j=next(j for j,x in enumerate(bins) if x>=w)
        bins[j]-=w
        if j<len(small):put(i,w,(small[j],))
    assert not any(bins)
    for j in range(c):assert counts[j]==(D[j] if j<m else d)+int(j==uns or (j==unt and w0%2))
    for i,x,y,w in bridges:
        if direct:
            assert i not in ordinary[x] and y not in ordinary[x] and i not in ordinary[y] and x not in ordinary[y]
        else:
            for j,other in [(x,y),(y,x)]:
                if j>=m:assert i not in ordinary[j] and other not in ordinary[j]
    if eta:
        for (i,w),pr in allocated.items():
            if pr==(u,) and i!=P:assert w<=t-s//2-1
    return (t,mode,min(u,3),bool(q),d%2,bool(mixed),bool(uns),bool(unt),sig==0)
def exact_six(t,a,d,n,L):
    assert (t,a,d,n)==(6,14,21,7)
    S=states(t,a,d,n);c=at(S,L,t);v=c-2
    D1=5*(L-6)+d;Ds=2*(L-9)+d
    odd=D1%2+Ds%2;mixed=int(odd%2 and v%2);BS=odd//2+mixed;BT=(v-mixed+1)//2
    Hs=(Ds-1)//2 if odd==2 or mixed else (Ds+1)//2
    p,r=divmod(Hs,5)
    need={0:[],1:[1],2:[2],3:[3],4:[1,3]}[r]
    for na in range(BS+BT+1,v+1):
        nb=v-na
        if nb<p+bool(r):continue
        counts={1:na-BS-BT-int(1 in need),2:nb-p-int(2 in need),3:nb-p-int(3 in need),4:na}
        if min(counts.values())<0:continue
        if all(sum(w*counts[w] for w in counts if w<z)>=z-1 for z in counts if counts[z]):
            return ((1,4),(2,3),na)
    raise AssertionError(L)
def main():
    summary=Counter();exacts=[];covered_classes=Counter();unbounded=Counter();bounded_uses=Counter()
    for t in range(6,21):
        data=json.load(open(f't{t}.json'));pool=[]
        for a,d,n,lo,hi,step,J,mode in data['covered']:
            pool.append((a,d,n,lo,hi,step,J,mode));covered_classes['main']+=1;unbounded['main']+=hi is None
        if t<14:
            data=json.load(open(f'direct{t}.json'))
            for a,d,n,lo,hi,step,why in data['covered']:
                pool.append((a,d,n,lo,hi,step,None,'direct'));covered_classes['direct']+=1;unbounded['direct']+=hi is None
        if t<=7:
            data=json.load(open(f'hetero{t}.json'))
            for a,d,n,lo,hi,step,val in data['covered']:
                JA,JB,f,mode=val
                pool.append((a,d,n,lo,hi,step,(JA,JB,f),'hetero'+mode));covered_classes['hetero']+=1;unbounded['hetero']+=hi is None
        fails=data['failed']
        for a,d,n,lo,hi,step,why in fails:
            assert hi is not None,(t,a,d,n)
            S=states(t,a,d,n)
            for L in range(lo,hi+1,step):
                b=L+2-a;c=at(S,L,t)
                if c==L:bounded_uses['c=L']+=1;continue
                if c<L and (2*b<=5*a or a>=27 and b<=3*a):bounded_uses['short c']+=1;continue
                assert t==6
                J=exact_six(t,a,d,n,L)
                typ=replay(t,a,d,n,L,J,'exact');summary['exact']+=1;exacts.append((a,b,c,t,d,n,J))
        # representative at low endpoint and some high/ray endpoints, stratified by parity etc
        samples={}
        for a,d,n,lo,hi,step,J,mode in pool:
            for L in (lo,lo+step if hi is None or lo+step<=hi else lo):
                c=at(states(t,a,d,n),L,t)
                if c>30000:continue
                u,q=divmod(n,t-1)
                key=(mode,min(u,3),bool(q),d%2,c%2,L%2,hi is None, t*(t-1)-d in (1,2,3,4))
                samples.setdefault(key,(a,d,n,L,J,mode))
        for a,d,n,L,J,mode in samples.values():
            typ=replay(t,a,d,n,L,J,mode);summary[mode]+=1
        print('t',t,'replayed',len(samples),'prior bounded',dict(bounded_uses),flush=True)
    print('covered classes',covered_classes,'unbounded',unbounded,'replay',summary,'bounded uses',bounded_uses)
    print('exact nine',exacts)
if __name__=='__main__':main()
