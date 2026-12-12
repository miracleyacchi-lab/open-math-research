def uniform(d,b,c,m,v):
    if d<3 or b<2 or m%b:return False
    n=m//b
    if n<1 or n>=min(d,c):return False
    h=d-n
    for q in range(min(v//b,c-n-1)+1):
        k=c-n-q;kap=h*k-(m-n)
        if kap<=0:return True
        if h<n or k<n:continue
        H=min(b-1,h//n)
        if kap<=n*min(q+n-1,H*(k-1)):return True
    return False
def packet_validate(d,b,c,m,v,ns,qs,es,cs):
    assert len(ns)==len(qs)==b and sum(ns)==m and sum(qs)<=v
    assert all(isinstance(x,int) for x in ns+qs)
    hs=[d-n for n in ns];ks=[c-n-q for n,q in zip(ns,qs)]
    kap=[max(0,h*k-(m-n)) for h,k,n in zip(hs,ks,ns)]
    assert all(n>=0 and q>=0 and h>=1 and k>=1 for n,q,h,k in zip(ns,qs,hs,ks))
    assert len(es)==len(cs)==b and all(len(z)==b for z in es+cs)
    for j in range(b):
        assert sum(es[j])<=qs[j] and sum(cs[j])<=1
        for l in range(b):
            e,w=es[j][l],cs[j][l]
            assert isinstance(e,int) and e>=0 and w in (0,1)
            assert not w or ns[j]>=2
            assert not(e or w) or (j!=l and ns[j]>0)
    for l in range(b):
        J=[j for j in range(b) if es[j][l] or cs[j][l]]
        assert sum(ns[j] for j in J)<=hs[l]
        assert all(es[j][l]+(ns[j]-1)*cs[j][l]<=ks[l]-1 for j in J)
        assert sum(ns[j]*(es[j][l]+(ns[j]-1)*cs[j][l]) for j in J)>=kap[l]
    return kap
