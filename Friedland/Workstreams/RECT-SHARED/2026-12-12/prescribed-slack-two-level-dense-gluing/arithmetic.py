def verify(a,S,h):
    w=a-1;delta=a-2;E=a*(h-delta)-1
    b=h*E-S;c=w*b-a*h+w*delta+1;r=w*b-h
    assert h%delta==0
    g=h//delta;s,v=divmod(S,delta)
    es=[delta*(E-1)]*s+([delta*E-v] if v else [])+[delta*E]*(g-s-bool(v))
    qs=[w*e-delta for e in es]
    T=[b+delta]*(w-1)+[b-a*h+w];P=[b+h]*(w-1)+[b-w*h]
    assert len(es)==g and sum(es)==b and sum(qs)==sum(P)==r and sum(T)==c
    assert min(es)>0 and min(T)>0 and min(P)>0
    assert a<=b<c<w*(b-1) and (a!=3 or b>=5)
    assert r*(a+b+c-2)-a*b*c==S and 0<=S<a+b+c-2
    for t,p in zip(T,P):
        L=[t-((p-t)*e)//delta for e in es]
        assert all(0<=d<=q for d,q in zip(L,qs))
        assert p-sum(L) in (0,S//delta) and sum(L)<=p<=sum(qs)
count=0
for a in range(3,53):
    for S in range(20):
        for j in range(20):
            delta=a-2;h=((S+a+1+delta-1)//delta+j)*delta
            verify(a,S,h);count+=1
print("ARITHMETIC",count)
