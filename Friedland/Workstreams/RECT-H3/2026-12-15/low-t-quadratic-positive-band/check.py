from random import Random
from collections import Counter
from even_reference import reserve,complete,sizes
rng=Random(202612151920)

def route(a,b,c,t,d,full=False):
    L,R,E=sizes(a,b,c); assert E==t*(L-t+1)+d
    big=d>=t;assert (t>=14 and d%2 and d<=2*(t*t//16)) if big else (t>=14 and 1<=d<t)
    assert a>=2*t+1 and 3*(L-4*t)>2*t-3 and L-4*t>=9 and R>=L+1
    n=t*c-R;sig=R*L-c*E;T=t*(t-1)//2
    if n<=0:return ('prefix',)
    u,q=divmod(n,t-1);eta=int(q>0);v=c-u-eta;s=t-q;off=u+eta
    assert u>=6 and v>=25 and 0<=sig<L+c
    h=(d-1)//2 if big else 0
    I=reserve(t,h) if big else set();J=sorted(set(range(1,t))-I); assert complete(J)==T-h
    if big:assert min(I)>=(t+1)//2-1
    D=(t-1)*(L-t)+d; Ds=(q*(L-2*t+q+1)+d)*eta;Ts=s*(s-1)//2*eta
    w0=1 if big else d
    assert u*D+Ds+v*w0==2*(v*(T-h)+Ts)-sig
    odds=list(range(u)) if D%2 else []
    if Ds%2:odds.append(u)
    smallpairs=list(zip(odds[::2],odds[1::2]));last=odds[-1] if len(odds)%2 else None
    mixed=int(last is not None and v%2 and w0%2)
    Bs=len(smallpairs)+mixed;Ht=off+Bs+1 if mixed else None
    if mixed:smallpairs.append((last,Ht))
    unmatched=last if last is not None and not mixed else None
    Bt=(v-mixed+1)//2
    assert Bs+mixed+eta<=u
    paired={k for pr in smallpairs for k in pr}
    def extra(i):return w0 if mixed and i==last else int(i in paired)
    H=[(D-extra(i)+(i==unmatched))//2 for i in range(u)]
    Hs=(Ds-extra(u)+(u==unmatched))//2 if eta else 0
    assert min(H)>=3*T
    l=(t+q+1)//2 if eta else 0;K=[w for w in J if 2<=w<l];P=sum(K);p=(Hs+P-1)//P if eta else 0
    M=v-Bs-mixed-p
    if big:
        assert M>=u and v-Bs-Bt-mixed-1>=u
    else:
        assert M>=u+1 and M>=Bt
        if d==1:assert v-Bs-Bt-mixed-1>=u
        if d==2:assert v-Bs-2>=2*u
    for ss,DD,ell in [(1,D,t)]+([(s,Ds,l)] if eta else []):
        A=a-ss;B=b-ss;den=ell*(ell-1)
        assert A>=2*ell and 2*d<=den and R-ss-1>=A+B-1
        for r in range(2,2*ell+1):
            delta=max(2*ell-r,0)**2//4
            assert (A-r)*(B-r)*den >= (DD+1)*delta
            assert ((A-r)*(B-r)-(r==2))*den >= (DD-1)*delta
            if not big and mixed:assert ((A-r)*(B-r)-max(0,d+2-r))*den >= (DD-d)*delta
    typ=('wide' if big else 'small',t,mixed,q>0,unmatched is not None,(v-mixed)%2)
    if not full:return typ
    asg={};loads=Counter()
    def put(j,w,pr):
        assert (j,w) not in asg and j not in pr;asg[j,w]=pr
    def preload(j,stars,bans):
        i=next(i for i in range(u) if i not in bans and loads[i]<2)
        loads[i]+=1;H[i]-=sum(stars);assert H[i]>=0
        for w in stars:put(j,w,(i,))
    def nextt(j):return off+(j-off+1)%v
    def prev(j):return off+(j-off-1)%v
    for j in range(off,c):
        for w in I:put(j,w,(nextt(j),))
    if mixed:preload(Ht,J,{last})
    for j,pr in enumerate(smallpairs):
        wt=w0 if mixed and pr[-1]==Ht else 1
        put(off+j,wt,pr);preload(off+j,[w for w in J if w!=wt],set(pr))
    if eta:preload(u,list(range(1,s)),{k for pr in smallpairs if u in pr for k in pr})
    others=[j for j in range(off+Bs,c) if j!=Ht]
    def intermediate(groups):
        if not eta or not Hs:return
        rem=Hs
        # Final partial group first, permitting selection of an unspent unit if needed.
        final=rem%P
        if final:
            unit=int(final in (1,P-1));goal=final-unit
            poss={0:()}
            for w in K:poss.update({k+w:val+(w,) for k,val in list(poss.items()) if k+w<=goal})
            take=list(poss[goal])+([1] if unit else [])
            j=next(j for j in groups if not unit or (j,1) not in asg)
            groups=[k for k in groups if k!=j];rem-=sum(take)
            for w in take:put(j,w,(u,))
        for j in groups[:rem//P]:
            rem-=P
            for w in K:put(j,w,(u,))
        assert rem==0
    if not big:intermediate(others[:p]);Bdonors=others[p:p+Bt]
    else:Bdonors=others[:Bt]
    ts=[j for j in range(off,c) if j!=Ht];unt=ts.pop() if len(ts)%2 else None
    k=len(ts)//2;tslots=list(zip(ts[:k],ts[k:]))+([(unt,)] if unt is not None else [])
    bans=[set(pr)|({prev(j) for j in pr} if big else set()) for pr in tslots]
    if big:
        for pr in tslots:
            if len(pr)==2:assert prev(pr[0])!=pr[1] and prev(pr[1])!=pr[0]
    avail=set(Bdonors);assigned=[]
    for i,ban in enumerate(bans):
        got=next((j for j in avail if j not in ban),None)
        if got is not None:avail.remove(got);assigned.append(got);continue
        got=next(iter(avail));k=next(k for k,j in enumerate(assigned) if j not in ban and got not in bans[k])
        assigned.append(assigned[k]);assigned[k]=got;avail.remove(got)
    for j,pr in zip(assigned,tslots):put(j,w0 if len(pr)==2 else (w0+1)//2,pr)
    if big:intermediate(others)
    rest=sorted(((w,j) for j in range(off,c) for w in J if (j,w) not in asg),reverse=True)
    counts=Counter(w for w,j in rest)
    for w in counts:assert sum(k*counts[k] for k in range(1,w))>=u*(w-1)
    H.append(sum(w for w,j in rest)-sum(H));assert H[-1]>=0
    for w,j in rest:
        i=next(i for i,k in enumerate(H) if k>=w);H[i]-=w
        if i<u:put(j,w,(i,))
    assert not any(H)
    ncounts=Counter();ordinary=[set() for _ in range(c)];bridges=[]
    for (j,w),pr in asg.items():
        if len(pr)==1:
            k=pr[0];ncounts[k]+=2*w;ordinary[k].add(j)
        else:
            x,y=pr;ncounts[x]+=w;ncounts[y]+=w;bridges.append((j,x,y))
    for j,x,y in bridges:
        assert j not in ordinary[x] and j not in ordinary[y]
        assert x not in ordinary[y] and y not in ordinary[x],(j,x,y)
    for k in range(c):
        dem=D if k<u else Ds if eta and k==u else d
        assert ncounts[k]==dem+int(k==unmatched or (k==unt and w0%2))
    return typ

def main():
    stats=Counter();samples={}
    for t in range(14,65):
        ds=list(range(1,t))
        if t>=14:ds+=list(range(t+(t%2==0),2*(t*t//16)+1,2))
        for d in ds:
            for _ in range(35):
                a=rng.randint(2*t+1,4*t+7);b=rng.randint(a,7*t+11);L=a+b-2;E=t*(L-t+1)+d
                lo=max(b+1,a*b*L//(E+1)-L+1);hi=min((a-1)*(b-1)-1,a*b*L//E-L)
                if lo>hi:continue
                c=rng.randint(lo,hi);typ=route(a,b,c,t,d);stats[typ[0]]+=1
                if typ[0]!='prefix' and t<=30 and c!=L and a<3*t and typ not in samples and c*t<100000:samples[typ]=(a,b,c,t,d)
    print('arithmetic and scalar-gate sampling:',stats,flush=True)
    print('low distinct examples:', {typ[0]:next((x for ty,x in samples.items() if ty[0]==typ[0] and x[3]==14),None) for typ in samples},flush=True)
    for x in samples.values():route(*x,full=True)
    route(33,34,35,14,1,True)
    print("t=14,w=9,d=1 sole exceptional arithmetic case: full route passed")
    print('complete constructions:',dict(Counter(k[0] for k in samples)),flush=True)
if __name__=='__main__':main()
