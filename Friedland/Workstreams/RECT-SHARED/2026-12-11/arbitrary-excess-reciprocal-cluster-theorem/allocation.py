"""Integer-only endpoint layout replay for the two-size theorem.
Compact transcription of the executed mixed.py allocation logic.
Proof and full actual-factor rank code are preserved in the accompanying archive.
"""
def endpoints(e,s,w):
    n=e+s;D=e*(e-1+w)-s*(s+1+w)
    return sorted({n+w-D//e,n+w-(D+e-1)//e})
def layout(s,e,K,w):
    assert s>=2 and e>=s*(s+1)*(2*s+5)
    n=e+s;R=n%(s+1);g=(n-R*(s+2))//(s+1);q=K-s-1
    assert g>=2*s*(s+2) and g*(s+1)+R*(s+2)==n and 0<=q<=s+1
    if not q:return
    D0=[R*((s+2) if j<q-1 else 1) for j in range(K)]
    A=s*(g*q//(s*K))
    counts=[A-s+(-D0[j])%s for j in range(K)]
    t,h=divmod(g*q-sum(counts),s)
    assert 0<=t<2*K
    for j in range(t):counts[j%K]+=s
    counts[-1]+=h
    assert min(counts)>=s and max(counts)<g and sum(counts)==g*q
    groups=[[] for _ in range(g)];i=0
    for j,d in enumerate(counts):
        for _ in range(d):
            groups[i%g].append(j);i+=1
    assert all(len(H)==len(set(H))==q for H in groups)
    D=[D0[j]+(s+1)*counts[j] for j in range(K)]
    assert min(D)>=s and sum(D)==n*q and sum(z%s!=0 for z in D)<=1
    rem=[z-s for z in D];flo=[z//s for z in rem];ceil=[(z+s-1)//s for z in rem]
    assert sum(flo)==sum(rem)//s and sum(ceil)==(sum(rem)+s-1)//s
    if w<=sum(flo):
        ws=[0]*K;left=w
        for j,z in enumerate(flo):ws[j]=min(left,z);left-=ws[j]
        assert not left
    else:
        ws=ceil.copy();left=w-sum(ws);assert left>=0;ws[0]+=left
    assert sum(ws)==w
    assert sum(min(z,s*(v+1)) for z,v in zip(D,ws))==min(n*q,s*(w+K))
if __name__=='__main__':
    count=0
    for s in range(2,31):
        E=s*(s+1)*(2*s+5)
        for e in (E,E+1,E+s,2*E+1):
            for w in {0,1,e//2,e-2,e-1}:
                for K in endpoints(e,s,w):
                    layout(s,e,K,w);count+=1
    print('mixed integer endpoint layouts',count)
