"""Independent verification of supplied integer witnesses only; no search or rank sampling."""
import gzip,json,collections
def ceil(n,d): return (n+d-1)//d
def local(b,g,T,ells):
    assert len(ells)==2
    B=b-g
    for t,ell in zip([T//2,(T+1)//2],ells):
        d=t-B
        D=4*b*B-2*T-(b+B-1)*t
        assert B>=3 and t>=b+1 and d>=2 and D>=2*(2*b+B-1)
        assert 0<=ell<=min(d,g) and ell!=1 and d-ell!=1 and B-2*d+ell>=3
def check(b,upper,z):
    R=(4*b**3+int(upper)*3*b)//(3*b+1)
    H=4*b*b-R; G=2*b+1
    L,delta=divmod(2*H,G); k=G-delta; T=L+1
    assert (z['n'],z['T_low'],z['delta'],z['k'])==(R,L,delta,k)
    assert 0<delta<G
    for pop,ells in zip([L,T],z['original_oracle']):local(b,0,pop,ells)
    assert len(z['original_oracle'])==2
    donor=recipient=0
    for packet in z['packets']:
        p,q,m=packet['p'],packet['q'],packet['repeat']
        assert p>=0 and q>=0 and p+q>0 and m>0
        donor+=m*p;recipient+=m*q
        assert (p*k>=q*delta if upper else p*k<=q*delta)
        g=packet['g']
        if not p*q:
            assert g==0;continue
        low,nhi=packet['low'],packet['high_count']
        assert 0<=nhi<g and low>0 and (low-L)%2==0
        rooms=[low+2]*nhi+[low]*(g-nhi)
        assert sum(rooms)==delta and all(x>= (3 if L%2 else 4) for x in rooms)
        assert R<=4*b*(b-g)
        assert len(packet['oracle'])==2
        for pop,ells in zip([L,T],packet['oracle']):local(b,g,pop,ells)
        # donor j occupies exact interval [jk,(j+1)k); use interval intersections.
        total=min(p*k,q*delta); start=0
        base=ceil(T,2); bad0=T%2
        E0=g*(4*b-base+bad0)
        adjustments=collections.Counter(); slack=b
        for room in rooms:
            M=(L+room)//2; assert 2*M==L+room
            end=min(total,start+q*room)
            lam={}
            if end>start:
                for j in range(start//k,(end-1)//k+1):
                    v=min((j+1)*k,end)-max(j*k,start)
                    assert 0<=j<p and 0<v<=k
                    lam[j]=v
            cnt=sum(ceil(v,2*q) for v in lam.values())
            active=end-start+2*cnt
            assert sum(lam.values())==end-start
            assert active<=b and 2*(active-cnt)+M<=4*b and M>=cnt+3
            slack=min(slack,b-active)
            assert base>=cnt and M>=base+bad0 and (not bad0 or T>=3)
            for j,v in lam.items():
                D=ceil(T-v,2);bad=(T-v)%2; used=v+2*ceil(v,2*q)
                assert D>=cnt and M>=D+bad and used<=T and (not bad or T-used>=3)
                adjustments[j]+=base-D+bad-bad0
            start=end
        assert start==total
        E=E0+max([0,*adjustments.values()])
        assert packet['maxE']==E and packet['min_separator_slack']==slack
        assert packet['selected']==p*T+q*L and p*T+q*L+E<=R
    assert donor+recipient==b//2 and donor*T+recipient*L==R
    return len(z['packets'])
counts=collections.Counter(); failures=[]; rows=0; packet_count=0
with gzip.open('plans.jsonl.gz','rt') as f:
    for line in f:
        z=json.loads(line);b=z['b'];assert b==4+2*rows;rows+=1
        flags=[]
        for upper,key in [(False,'lower'),(True,'upper')]:
            ok=z[key] is not None;flags.append(ok)
            if ok:packet_count+=check(b,upper,z[key])
        counts[tuple(flags)]+=1
        if not all(flags): failures.append((b,*map(int,flags)))
        if b>=318:assert all(flags)
assert rows==4998
print("Independent supplied-witness validator PASS; rows",rows,"packets",packet_count,"flags",dict(counts))
print("Failures",failures)
print("Last",failures[-1])
