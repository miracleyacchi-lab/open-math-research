"""Independent witness-only arithmetic checker for the proposed two-lane extension."""
import gzip,json,collections,sys
def ceil(n,d):return (n+d-1)//d
def local(b,g,T,ells):
    assert len(ells)==2
    B=b-g
    for t,l in zip((T//2,ceil(T,2)),ells):
        d=t-B; D=4*b*B-2*T-(b+B-1)*t
        assert B>=3 and t>=b+1 and d>=2 and D>=2*(2*b+B-1)
        assert 0<=l<=min(d,g) and l!=1 and d-l!=1 and B-2*d+l>=3
def check(b,upper,z):
    R=(4*b**3+int(upper)*3*b)//(3*b+1)
    H=4*b*b-R;G=2*b+1;L,d=divmod(2*H,G);k=G-d;T=L+1
    assert 0<d<G and (z['n'],z['L'],z['k'],z['delta'])==(R,L,k,d)
    assert len(z['orig_oracle'])==2
    for pop,e in zip((L,T),z['orig_oracle']):local(b,0,pop,e)
    ps=qs=0
    for x in z['packets']:
        p,q,m=x['p'],x['q'],x['repeat']
        assert p>=0 and q>=0 and p+q>0 and m>0
        ps+=p*m;qs+=q*m
        assert (p*k>=q*d if upper else p*k<=q*d)
        g=x['g']
        if not p*q:
            assert g==0;continue
        assert g>0 and len(x['columns'])==g and R<=4*b*(b-g)
        assert len(x['oracle'])==2
        for pop,e in zip((L,T),x['oracle']):local(b,g,pop,e)
        rooms=[];donors=collections.Counter();E0=g*(4*b-ceil(T,2)+T%2);adjust=collections.Counter()
        F=0
        for c in x['columns']:
            dr=c['d'];rooms.append(dr)
            assert dr>=(3 if L%2 else 4) and (L+dr)%2==0
            M=(L+dr)//2;F+=4*b-M
            lam=dict(c['lambdas']);assert len(lam)==len(c['lambdas'])
            assert all(0<=j<p and 0<v<=k for j,v in lam.items())
            assert sum(lam.values())<=q*dr and (not upper or sum(lam.values())==q*dr)
            W=2*q
            bin_sizes=[]
            for j,v in lam.items():
                donors[j]+=v
                cnt=ceil(v,W)
                bin_sizes.extend([W+2]*(cnt-1)+[v-W*(cnt-1)+2])
            assert sorted(c['sizes'])==sorted(bin_sizes)
            J=len(bin_sizes);A=sum(bin_sizes);nu=2*(A-J)
            assert 4*b-nu-M>=0 and M>=J+3
            if A>b:
                ids=c['lane1'];assert len(ids)==len(set(ids)) and all(0<=i<J for i in ids)
                lane=sum(c['sizes'][i] for i in ids)
                assert lane<=b-3 and A-lane<=b-3
            else: assert c['lane1'] is None
            D0=ceil(T,2);bad0=T%2
            assert D0>=J and M>=D0+bad0 and (not bad0 or T>=3)
            for j,v in lam.items():
                D=ceil(T-v,2);bad=(T-v)%2;used=v+2*ceil(v,W)
                assert D>=J and M>=D+bad and used<=T and (not bad or T-used>=3)
                adjust[j]+=D0-D+bad-bad0
        assert sum(rooms)==d
        assert all(v<=k for v in donors.values()) and (upper or sum(donors.values())==p*k)
        E=E0+max([0,*adjust.values()])
        assert (x['maxE'],x['Fcommon'],x['S_D'],x['S_Q'])==(E,F,p*T,q*L)
        assert p*T+q*L+F<=R and p*T+E<=R
    assert ps+qs==b//2 and ps*T+qs*L==R
old=set()
with gzip.open(sys.argv[1],'rt') as f:
    for l in f:
        z=json.loads(l)
        for k in ('lower','upper'):
            if z[k] is None:old.add((z['b'],k))
seen=set();passed=[];failed=[]
for l in open('DELTA.jsonl'):
    z=json.loads(l);i=(z['b'],z['side'])
    assert i in old and i not in seen
    seen.add(i)
    if z['witness'] is None:failed.append(i)
    else:
        check(z['b'],z['side']=='upper',z['witness']);passed.append(i)
assert seen==old
assert len(seen)==51 and len(passed)==20 and len(failed)==31 and max(b for b,k in failed)==154
print('Independent exact delta supplied witnesses PASS:',len(seen),'tested old unknowns;',len(passed),'new integer witnesses;',len(failed),'method failures.')
print('Pass',passed)
print('Remaining',failed)
