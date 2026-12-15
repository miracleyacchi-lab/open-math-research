from collections import Counter

def fmt(A,B,C):
    L=A+B-2;s=A//2;r=(A*B*C+L+C-1)//(L+C);m,q=divmod(r,s)
    return L,s,r,m,q,2*B*C-m*(L+C),m-B,2*B-m,C-m

def gate(A,B,C):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    return (A%2==0 and A>=6 and B>=4 and L<C<(A-1)*(B-1) and
            1<=q<s and 2*q>=s and D>=0 and ell>=2 and D+4<=k and
            r-C>=(k-1)//2 and de<=2*q+B+2*D+1 and de<=2*q+k+ell-3)

def negative(A,B,C):
    L,s,r,*_=fmt(A,B,C)
    a,b=sorted((A,B));E=a*b-r
    t=max(i for i in range(1,a+1) if i*(L-i+1)<=E)
    return E>t*L,t

def check_gate(A,B,C):
    assert gate(A,B,C)
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    low=s-q
    # Explicit directed cycle: alternating pairs, then high tail.
    counts=[j for _ in range(low) for j in (m,m+1)]+[m+1]*(q-low)
    assert len(counts)==s and sum(counts)==r
    for idx,Mi in enumerate(counts):
        Mj=counts[idx-1]
        Ki=2*B-Mi;Li=C-Mi;Dj=Mj-B;dj=Dj+2
        assert B<=Mi<C and B<=Mj<C and 2<=dj<=Ki<=B
        assert B>=Ki+Dj-1
        assert r-C>=(Ki-1)//2
        S=2*(r-Mi)+Mj*Dj-Ki*Li
        if Mi==m:
            assert Mj==m+1 and S==-de+2*q+B+2*D+1>=0
        elif Mj==m:assert S==-de+2*q+k+ell-3>=0
        else:assert S==-de+2*q+k+ell-3+B+2*D+1>=0
        assert max(0,Ki*Li-Mj*dj)<=2*(r-Mi-Mj)
    return negative(A,B,C)

def gate_sym(A,B,C):
    assert A%2==0 and A>=6 and B>=4
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    assert L<C<(A-1)*(B-1)
    if q==0:
        assert m>B and m<C and 3<=k<B and r>C
        assert m*(L+C)>=2*B*C
        return 'divisible'
    if de in (1,2):
        assert q==1 and m>B and m<C and 3<=k<B
        H=s*k-L;v=s*m-C
        assert H>=1 and v>=H
        w,d=divmod(D,k-2)
        assert w<=s-2
        if w==s-2:
            j=(H+3)//2
            assert j<=k and j-1<=v and d==k-2-H
        return 'deficit12'

def clipgate(A,B,C):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    if not(A%2==0 and A>=6 and B>=4 and L<C<(A-1)*(B-1) and 1<=q<s):return False
    assert D>=0 and k>=3 and m+1<C
    if r-C<(k-1)//2:return False
    z=min(q,s-q)
    counts=[j for _ in range(z) for j in (m,m+1)]+[m+int(2*q>s)]*(s-2*z)
    assert len(counts)==s and sum(counts)==r
    for i,Mi in enumerate(counts):
        Mj=counts[i-1]
        K=2*B-Mi;l=C-Mi;d=min(Mj-B+2,K)
        if Mj*d+2*(r-Mi-Mj)<K*l:return False
    return True
if __name__=='__main__':
    co=Counter();sym=Counter();cl=Counter();best={};clbest={}
    for A in range(6,51,2):
        for B in range(4,71):
            L=A+B-2
            for C in range(L+1,min((A-1)*(B-1),400)):
                if gate(A,B,C):
                    neg,t=check_gate(A,B,C)
                    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
                    co['mixed total']+=1
                    if neg:co['mixed negative']+=1
                    if A>B and B%2:co['mixed odd short']+=1
                    if de>2:co['mixed deficit>2']+=1
                    for x in ('donor ell>=m','donor ell<m'):
                        if (ell>=m)==(x=='donor ell>=m'):co[x]+=1
                    if neg and de>2 and (A<=B or B%2):
                        key=(A>B and B%2==1,ell<m)
                        if key not in best or A*B*C<best[key][0]:best[key]=(A*B*C,(A,B,C),r,de)
                if clipgate(A,B,C):
                    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
                    cl['C total']+=1
                    if not gate(A,B,C):
                        cl['C outside A']+=1
                        cneg,t=negative(A,B,C)
                        if cneg:cl['C outside A negative']+=1
                        tag=(2*q<s,D+4>k,cneg)
                        if tag not in clbest or A*B*C<clbest[tag][0]:
                            clbest[tag]=(A*B*C,(A,B,C),r,de,q,k,D)
                if A>B:
                    g=gate_sym(A,B,C)
                    if g:
                        sym[g]+=1
                        if B%2:sym[g+' odd short']+=1
    print(sorted(co.items()))
    print(sorted(sym.items()))
    print(sorted(cl.items()))
    print('small clipped outside A',clbest)
    print('small mixed witnesses',best)
    for s in (3,4,5,11,32,100,999):
        for p in (0,1,2,7,100):
            T=4*s+2*p-3
            for extra in (0,1,100,100000):
                b=s*(2*p+1)*T+1+extra;c=b+2*s+2*p-1
                neg,t=check_gate(2*s,b,c)
                assert neg and t==s-1
                assert fmt(2*s,b,c)[4]==(s+1)//2
    print('140 mixed family regressions')
    for h in (2,3,4,10,31,100,10000):
        for n in (h+1,h+2,2*h,1000*h):
            a=2*h+1;b=2*h*n;c=(2*h+2)*n+2*h+1
            assert gate_sym(b,a,c)=='deficit12'
            assert negative(b,a,c)==(True,h-1)
    print('28 odd-short family regressions')
    for ss in (3,4):
        for nn in (100,101,1000,10000,10**6,10**12):
            A=2*ss;B=2*nn+1;C=3*B+6*ss-15
            assert clipgate(A,B,C) and not gate(A,B,C)
            assert negative(A,B,C)==(True,1)
    print('12 clipped family regressions')
    print('PASS')
