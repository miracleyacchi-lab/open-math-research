def pos(x):return max(0,x)
def subset(a,b,p,n,g,e):
    q=a*b-n
    assert a>=2 and b>=2 and p>=0 and q>0 and 0<=g<=n
    if not p:return 0
    if g>=b:return p*b
    ro=pos(a+b-2-q);re=pos(b-q);h=loss=0
    for s in range(min(a,g,b)+1):
        if s:loss+=pos(2*(s-1)-q)
        for t in range(min(e,a-s)+1):
            h=max(h,s*ro-loss+t*(re-pos(s-q))-pos(g-s-(a-s-t)*(b-s)))
    return p*g+min(p*(b-g),h)
def G(d,b,m,n):
    w=d*b-n
    assert w>0
    return n*min(d+b-2,w)+(m-n)*min(b,w)
def bound(d,a,b,c,m,n,counts):
    assert len(counts)==c and sum(g for g,e in counts)==n and sum(e for g,e in counts)==m-n
    assert all(g>=0 and e>=0 for g,e in counts)
    L=sum(subset(a,b,d-a,n,g,e) for g,e in counts)
    return L,G(d,b,m,n)-G(a,b,m,n)-L
def exact_sector(d,a,b,c,m,n,t,counts):
    q=a*b-n;L,beta=bound(d,a,b,c,m,n,counts)
    assert 0<q<=b and m>=c and L==(d-a)*b*c
    return d*b*(c+t)-q*pos(t-(m-c))

