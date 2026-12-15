from collections import Counter
from random import Random
from math import ceil
rng=Random(202612152123)

def sizes(a,b,c):
    L=a+b-2;R=(a*b*c+L+c-1)//(L+c);return L,R,a*b-R

def reserve(t,k,h):
    assert 3<=k<=(t-1)//2
    if k<=h<t:return {h}
    for m in range(1,t-k):
        lo=m*k+m*(m-1)//2;hi=m*(t-1)-m*(m-1)//2
        if lo<=h<=hi:
            inc=h-lo;q,r=divmod(inc,m)
            I={k+i+q+(i>=m-r) for i in range(m)}
            assert len(I)==m and min(I)>=k and max(I)<t and sum(I)==h
            return I
    raise AssertionError((t,k,h))

def complete(J):
    p=0
    for w in J:assert w<=p+1;p+=w
    return p

def route(a,b,c,t,d,band,full=False):
    L,R,E=sizes(a,b,c);w=L-4*t;n=t*c-R;sig=R*L-c*E;T=t*(t-1)//2
    assert 4<=a<=b<c<(a-1)*(b-1) and E==t*(L-t+1)+d and t<=a
    assert t<=d<=t*(t-1) and a>=2*t+1 and 3*w>2*t-3 and R>=L+1
    if band==21:assert t>=14 and d<=t*t//4-2
    elif band==22:assert t>=14 and d<=t*t//2-2
    else:assert t>=21 and d<=t*(t-7) and d<=t*t//4+(t//2+1)*w-2
    if n<=0:return ('prefix',band,t,d%2)
    u,q=divmod(n,t-1);eta=int(q>0);v=c-u-eta;s=t-q;off=u+eta
    assert u>=3 and v>=25 and 0<=sig<L+c
    h=d//2;e0=d%2;k=(t+1)//2-1
    if band==23:
        k=3
        while k*(k-1)//2-1<2*t:k+=1
    I=reserve(t,k,h);J=sorted(set(range(1,t))-I);assert complete(J)==T-h
    D=(t-1)*(L-t)+d;Ds=(q*(L-2*t+q+1)+d)*eta;Ts=s*(s-1)//2*eta
    assert u*D+Ds+v*e0==2*(v*(T-h)+Ts)-sig
    odds=list(range(u)) if D%2 else []
    if Ds%2:odds.append(u)
    smallpairs=list(zip(odds[::2],odds[1::2]));last=odds[-1] if len(odds)%2 else None
    mixed=int(last is not None and v%2 and e0)
    Bs=len(smallpairs)+mixed;Ht=off+Bs+1 if mixed else None
    if mixed:smallpairs.append((last,Ht))
    unmatched=last if last is not None and not mixed else None
    Bt=(v-mixed+1)//2 if e0 else 0
    paired={i for pr in smallpairs for i in pr}
    H=[(D-int(i in paired)+(i==unmatched))//2 for i in range(u)]
    Hs=(Ds-int(u in paired)+(u==unmatched))//2 if eta else 0
    assert min(H)>=3*T
    l=(t+q+1)//2 if eta else 0;K=[j for j in J if 2<=j<l];P=sum(K);p=(Hs+P-1)//P if eta else 0
    assert v-Bs-mixed-p>=u and v-Bs-Bt-mixed-1>=u
    for ss,DD,ell in [(1,D,t)]+([(s,Ds,l)] if eta else []):
        A=a-ss;B=b-ss;den=ell*(ell-1);z=A+B-4*ell
        assert A>=2*ell and d<=den+(ell+1)*z-2 and R-ss-1>=A+B-1
        for r in range(2,2*ell+1):
            delta=max(2*ell-r,0)**2//4
            assert (A-r)*(B-r)*den >= (DD+1)*delta
            assert ((A-r)*(B-r)-(r==2))*den >= (DD-1)*delta
    typ=(band,t,e0,mixed,bool(q),unmatched is not None,(v-mixed)%2 if e0 else 0)
    if not full:return typ
    asg={};loads=Counter()
    def put(j,w,pr):
        assert (j,w) not in asg and j not in pr;asg[j,w]=pr
    def preload(j,stars,bans):
        i=next(i for i in range(u) if i not in bans and loads[i]<3)
        loads[i]+=1;H[i]-=sum(stars);assert H[i]>=0
        for w in stars:put(j,w,(i,))
    def nextt(j):return off+(j-off+1)%v
    def prev(j):return off+(j-off-1)%v
    for j in range(off,c):
        for w in I:put(j,w,(nextt(j),))
    loads_to_apply=[]
    if mixed:loads_to_apply.append((Ht,J,{last}))
    for j,pr in enumerate(smallpairs):
        put(off+j,1,pr);loads_to_apply.append((off+j,[w for w in J if w!=1],set(pr)))
    if eta:loads_to_apply.append((u,list(range(1,s)),{i for pr in smallpairs if u in pr for i in pr}))
    for j,ws,bans in sorted(loads_to_apply,key=lambda load:sum(i<u for i in load[2]),reverse=True):
        preload(j,ws,bans)
    others=[j for j in range(off+Bs,c) if j!=Ht]
    ts=[j for j in range(off,c) if j!=Ht] if e0 else []
    unt=ts.pop() if len(ts)%2 else None
    m=len(ts)//2;tslots=list(zip(ts[:m],ts[m:]))+([(unt,)] if unt is not None else [])
    assert len(tslots)==Bt
    bans=[set(pr)|{prev(j) for j in pr} for pr in tslots]
    for pr in tslots:
        if len(pr)==2:assert prev(pr[0])!=pr[1] and prev(pr[1])!=pr[0]
    avail=set(others[:Bt]);assigned=[]
    for i,ban in enumerate(bans):
        got=next((j for j in avail if j not in ban),None)
        if got is not None:avail.remove(got);assigned.append(got);continue
        got=next(iter(avail));m=next(m for m,j in enumerate(assigned) if j not in ban and got not in bans[m])
        assigned.append(assigned[m]);assigned[m]=got;avail.remove(got)
    for j,pr in zip(assigned,tslots):put(j,1,pr)
    if eta and Hs:
        rem=Hs;groups=others
        final=rem%P
        if final:
            unit=int(final in (1,P-1));goal=final-unit
            poss={0:()}
            for w in K:poss.update({i+w:x+(w,) for i,x in list(poss.items()) if i+w<=goal})
            take=list(poss[goal])+([1] if unit else [])
            j=next(j for j in groups if not unit or (j,1) not in asg)
            groups=[i for i in groups if i!=j];rem-=sum(take)
            for w in take:put(j,w,(u,))
        for j in groups[:rem//P]:
            rem-=P
            for w in K:put(j,w,(u,))
        assert rem==0
    rest=sorted(((w,j) for j in range(off,c) for w in J if (j,w) not in asg),reverse=True)
    counts=Counter(w for w,j in rest)
    for w in counts:assert sum(i*counts[i] for i in range(1,w))>=u*(w-1)
    H.append(sum(w for w,j in rest)-sum(H));assert H[-1]>=0
    for w,j in rest:
        i=next(i for i,x in enumerate(H) if x>=w);H[i]-=w
        if i<u:put(j,w,(i,))
    assert not any(H)
    ncounts=Counter();ordinary=[set() for _ in range(c)];bridges=[]
    for (j,w),pr in asg.items():
        if len(pr)==1:
            i=pr[0];ncounts[i]+=2*w;ordinary[i].add(j)
        else:
            x,y=pr;assert w==1;ncounts[x]+=1;ncounts[y]+=1;bridges.append((j,x,y))
    for j,x,y in bridges:
        assert j not in ordinary[x] and j not in ordinary[y]
        assert x not in ordinary[y] and y not in ordinary[x]
    for i in range(c):
        dem=D if i<u else Ds if eta and i==u else d
        assert ncounts[i]==dem+int(i==unmatched or i==unt)
    return typ

def main():
    stats=Counter();samples={};witness={};minu={}
    for band in (21,22,23):
        for _ in range(45000):
            t=rng.randint({21:14,22:14,23:21}[band],{21:90,22:100,23:110}[band])
            a=rng.randint(2*t+1,4*t+9)
            b=rng.randint(a,8*t+15) if band!=23 or rng.random()<.30 else rng.randint(a,max(a,t*t*2))
            L=a+b-2;w=L-4*t
            hi={21:t*t//4-2,22:t*t//2-2,23:min(t*(t-7),t*t//4+(t//2+1)*w-2)}[band]
            low={21:2*(t*t//16)+1,22:t*t//4-1,23:t*t//2-1}[band]
            if hi<low:continue
            if rng.random()<.2:d=hi
            else:d=rng.randint(low,hi)
            E=t*(L-t+1)+d;lo=max(b+1,a*b*L//(E+1)-L+1);ch=min((a-1)*(b-1)-1,a*b*L//E-L)
            if lo>ch:continue
            c=rng.randint(lo,ch);typ=route(a,b,c,t,d,band);stats[band]+=1
            if typ[0]=='prefix':continue
            key=(band,d%2,typ[3],typ[4],typ[5],typ[6],t<=({21:18,22:18,23:25}[band]))
            if c*t<=150000 and key not in samples:samples[key]=(a,b,c,t,d,band)
            R=a*b-E;u=(t*c-R)//(t-1)
            if u<=4 and c*t<150000:samples.setdefault((band,"low_u",u,typ[2:]),(a,b,c,t,d,band))
            if a<3*t and c!=L:
                if band not in witness or (d/(t*(t-1)))>(witness[band][4]/(witness[band][3]*(witness[band][3]-1))):witness[band]=(a,b,c,t,d,band)
            R=a*b-E;u=(t*c-R)//(t-1)
            if band not in minu or u<minu[band][0]:minu[band]=(u,a,b,c,t,d)
        print("band",band,"arithmetic checks",stats[band],flush=True)
    for x in samples.values():route(*x,full=True)
    print("complete allocation replays:",dict(Counter(k[0] for k in samples)),flush=True)
    print("examples a<3t,c!=L, high d/(t(t-1)):",witness,flush=True)
    print("minimum sampled u:",minu,flush=True)
if __name__=='__main__':main()
