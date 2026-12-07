from math import gcd,lcm
from random import Random

def params(s,k):
    d=s-1; H=d-1; N=s*d*d
    m=(N+k-1)//k-d; W=m-d; S=k*(m+d)-N; A=d*d-k
    r=s*W+k
    assert r==(s*m*m+m+d-1)//(m+d)
    assert s*A==k*(W+H)-S
    return d,H,m,W,S,A,r

def components(s,k):
    n=s-k
    sizes=[2]*n+[1]*(k-n)
    comps=[]; i=0
    for p in sizes:
        comps.append(tuple(range(i,i+p))); i+=p
    assert i==s and len(comps)==k
    return comps

def plan(s,k,full=False):
    d,H,m,W,S,A,r=params(s,k)
    assert (s+1)//2<=k<s and (s-k)%2==0 and 0<=S<s-k and A%2==1
    comps=components(s,k); n=s-k
    R=[[0,0] for _ in range(s)]; omega=W%2; offenders=0
    for c in comps:
        t0=H+omega; t1=H-omega
        if (t0-len(c))%2:
            sg=1 if offenders%2==0 else -1; offenders+=1
            t0+=sg; t1-=sg
        for j,t in enumerate((t0,t1)):
            if len(c)==1: R[c[0]][j]=t
            else:
                a=t//2; a-=1-a%2
                R[c[0]][j]=a;R[c[1]][j]=t-a
    eps=offenders%2
    assert eps==S%2
    D=[[(A-R[i][j])//2 for j in range(2)] for i in range(s)]
    assert all((A-R[i][j])%2==0 and R[i][j]>=1 for i in range(s) for j in range(2))
    output=[]
    for j,w in enumerate((W//2,(W+1)//2)):
        shortage=k*w-sum(di[j] for di in D)
        assert shortage==(S+(eps if j==0 else -eps))//2
        assert 0<=shortage<=s
        for i in range(shortage): D[i][j]+=1;R[i][j]-=2
        assert sum(di[j] for di in D)==k*w
        assert all(1<=R[i][j]<=2*H and D[i][j]>=0 for i in range(s))
        q3=2+w%2;q2=(w-3*q3)//2
        assert q2>0 and 2*q2+3*q3==w
        y=[di[j]%2 for di in D]
        # A double component has total y strictly below 2q3. Singles can exceed it.
        limits=[2*q3-1 if len(c)==2 else 2*q3+y[c[0]] for c in comps]
        upper=[lim-(lim-sum(y[i] for i in c))%2 for c,lim in zip(comps,limits)]
        low=sum(y); high=sum(upper); left=q3*k-low
        assert left>=0 and left%2==0 and q3*k<=high
        for c,U in zip(comps,upper):
            add=min(left,U-sum(y[i] for i in c));y[c[0]]+=add;left-=add
        assert left==0
        x=[(di[j]-3*yi)//2 for di,yi in zip(D,y)]
        assert all(2*xi+3*yi==di[j] and xi>=0 and yi>=0 for xi,yi,di in zip(x,y,D))
        assert sum(x)==q2*k and sum(y)==q3*k
        for q,counts in [(q2,x),(q3,y)]:
            for c in comps:
                T=sum(counts[i] for i in c)
                assert (T+q-1)//q<=d//2
                if len(c)==2:assert T<2*q
            if full: output.append((j,2 if q==q2 else 3,pack(q,k,comps,counts)))
    assert all(sum(R[i][j] for i in c for j in range(2))<=2*H for c in comps)
    return m,W,S,R,output

def pack(q,k,comps,counts):
    # Explicit component-wise cyclic packing and subset sum of 1/2 occupancies.
    s=len(counts); slots=[{} for _ in range(q)]; offset=0
    for c in comps:
        T=sum(counts[i] for i in c); base,rem=divmod(T,q)
        occ=[base]*q
        for t in range(rem):occ[(offset+t)%q]+=1
        offset=(offset+T)%q
        if len(c)==1:
            for t,v in enumerate(occ):
                if v:slots[t][c[0]]=v
        else:
            assert base<=1 and T<2*q
            ones=[t for t,v in enumerate(occ) if v==1];twos=[t for t,v in enumerate(occ) if v==2]
            u=counts[c[0]]; b=min(len(twos),u//2); a=u-2*b
            assert 0<=a<=len(ones)
            chosen=set(ones[:a]+twos[:b])
            for t,v in enumerate(occ):
                if v:slots[t][c[0] if t in chosen else c[1]]=v
    assert all(sum(sl.values())==k for sl in slots)
    actual=[0]*s
    for sl in slots:
        for i,v in sl.items():actual[i]+=v
        assert all(sum(i in sl for i in c)<=1 for c in comps)
    assert actual==counts
    return slots

def core_intercepts(comps):
    # Adjacent crossings: integer for a double, half-integer between components.
    b=[0]
    for l,c in enumerate(comps):
        if l:b.append(b[-1]+2*l-1)
        if len(c)==2:b.append(b[-1]+2*l)
    assert len(b)==sum(map(len,comps))
    return b

def check_intercepts(s,k):
    cs=components(s,k);b=core_intercepts(cs)
    for l,c in enumerate(cs):
        a=[bi-2*i*l for i,bi in enumerate(b)]
        assert tuple(i for i,v in enumerate(a) if v==min(a))==c

def main():
    n=survivors=0; samples=[]
    for s in range(100,301):
        for k in range((s+1)//2,s):
            d,H,m,W,S,A,r=params(s,k)
            if (s-k)%2 or S>=s-k:continue
            assert A%2==1
            plan(s,k);n+=1
            G=lcm(gcd(r,2*s),gcd(r,m))
            if s-k-S>=G and S>0:survivors+=1
            if len(samples)<4 and S>0:samples.append((s,k,m,S))
    rng=Random(20261207); extra=0
    while extra<1000:
        s=rng.randint(100,2000); k=rng.randrange((s+1)//2,s)
        _,_,_,_,S,_,_=params(s,k)
        if (s-k)%2 or S>=s-k:continue
        plan(s,k);extra+=1
    for s,k,m,S in samples:
        _,W,_,R,blocks=plan(s,k,True);check_intercepts(s,k)
        print('explicit',s,k,m,S,'head_width',W,'slots',sum(len(b[2]) for b in blocks),'max_component_residual',max(sum(R[i][j] for i in c for j in range(2)) for c in components(s,k)),flush=True)
    for s in range(4,100):
        for k in range((s+1)//2,s+1):check_intercepts(s,k)
    print('ALL',n,'positive-cap first widths (including S=0); previously surviving',survivors,'; random large',extra,'; explicit full packings',len(samples),'PASS')
if __name__=='__main__':main()
