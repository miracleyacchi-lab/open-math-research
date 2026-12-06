from math import gcd

def ceildiv(x,y): return -(-x//y)

def criterion(a,b,d):
    S=a+b-2; D=S+d; r=a*b-D
    if not (4<=a<=b and 2<=d<=b-2 and D>=1 and r>=1): return None
    if (D-1)%d: return None
    L=(D-1)//d; q=ceildiv(d-1,L)
    if L<3 or L+1+q*L>b: return None
    return S,D,r,L,q

def family(j):
    a=21*j+7;b=77*j+28;d=49*j+16
    S,D,r,L,q=criterion(a,b,d)
    h=11*j+3;c=h*S
    assert D==147*j+49 and r==h*D and L==3
    assert a<=b<=c<=(a-1)*(b-1)
    assert r==ceildiv(a*b*c,S+c)
    return a,b,c,r,d,L,q

def family_general(L,j):
    k=2*L+1; A=2*L*L-2*L-1
    a=k*(L*j+1); b=k*(A*j+2*L-2); d=k*k*j+4*(L+1)
    S,D,r,Lcheck,q=criterion(a,b,d)
    h=A*j+2*L-3;c=h*S
    assert Lcheck==L and D==k*a and r==h*D
    assert a<=b<=c<=(a-1)*(b-1) and r==ceildiv(a*b*c,S+c)
    return a,b,c,r,d,L,q

if __name__=='__main__':
    for j in range(10000):
        assert family(j)==family_general(3,j)
    for L in range(3,103):
        for j in range(100):family_general(L,j)
    print('20000 family arithmetic checks passed (10000 at L=3, 10000 over L=3..102)')
    eligible=perfect=old_no_period=0; examples=[]; formats=0
    # Count sorted critical original formats where r is expected, not just (a,b,d) triples.
    for a in range(4,41):
        for b in range(a,101):
            for d in range(2,b-1):
                v=criterion(a,b,d)
                if v is None:continue
                S,D,r,L,q=v
                lo=max(b,((r-1)*S)//(D+1)+1)
                hi=min((a-1)*(b-1),r*S//D)
                if hi<lo: continue
                eligible+=1;formats+=hi-lo+1
                assert ceildiv(a*b*lo,S+lo)==r and ceildiv(a*b*hi,S+hi)==r
                for c in (lo,hi):
                    assert r*d<=(r-c)*D
                    assert (r//D)*d+ceildiv(r%D,L)==ceildiv(r*d,D)
                if r*S%D==0:
                    c=r*S//D
                    if lo<=c<=hi:
                        perfect+=1
                        if D>b:
                            old_no_period+=1
                            if a<=12 and b<=60:examples.append((a,b,c,r,d,L,q))
    print('a=4..40, b=a..100:',eligible,'eligible (a,b,d) triples;',formats,'sorted critical formats;',perfect,'perfect formats;',old_no_period,'perfect with primitive D>b')
    print('small perfect examples:',examples[:30])
    print('family j=0:',family(0),'j=1:',family(1))
