from explore import *
from packing import local_gate
def verify_graph(A,B,C,M,F,Pchoice):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    assert sum(M)==r and sorted(M)==[m]*(s-q)+[m+1]*q
    rem=[]
    for h in range(s):
        assert h not in F[h] and (Pchoice[h] is None or (Pchoice[h]!=h and Pchoice[h] not in F[h]))
        d=M[h]-B-sum(2*B-M[g]-2 for g in F[h]);assert d>=0
        rem.append(d)
    for g in range(s):
        fs=[h for h in range(s) if g in F[h]]
        ps=[h for h in range(s) if Pchoice[h]==g]
        assert all(set(F[h])<=set(fs) for h in ps)
        assert local_gate(r,M,B,C,g,fs,ps,rem)
if __name__=='__main__':
    count=0
    for s in (6,8,10,18,32,100,200,1000):
        p=s-2;w=s-3;T=(2*p-1)*(2*s-2)-p*p-1
        for extra in (0,1,10**6,10**12):
            n=100*s*s+extra;A=2*s;B=p*n;C=(2*p-1)*B+T
            L,ss,r,m,q,de,D,k,ell=fmt(A,B,C)
            assert q==s//2 and m==(2*p-1)*n-1 and de==(p*p-1)*n+T+2*s-2
            assert B>=A and L<C<(A-1)*(B-1) and negative(A,B,C)==(True,1)
            x=[i%2 for i in range(s)]
            assert gate(A,B,C,x,w)
            assert k-1==n and n*(C-2*(m+1))>2*r
            count+=1
    print('unbounded full-window family',count,'formula/gate samples')
    count=0
    for s in (4,5,6,10,20,100,1000):
        A=2*s;B=5;C=3*s+2
        L,ss,r,m,q,de,D,k,ell=fmt(A,B,C)
        assert (r,m,q,de)==(6*s-1,5,s-1,5*(s-1)) and negative(A,B,C)==(True,1)
        assert L<C<(A-1)*(B-1)
        verify_graph(A,B,C,[m]+[m+1]*(s-1),[[] for _ in range(s)],[None]+[0]*(s-1))
        assert not clipgate(A,B,C)
        count+=1
    print('odd short axis star family',count,'formula/graph samples')
    count=0
    for s in (4,9,14,24,104,1004):
        A=2*s;B=6;C=(14*s+19)//5
        L,ss,r,m,q,de,D,k,ell=fmt(A,B,C)
        assert (r,m,q)==(7*s-1,6,s-1) and L<C<(A-1)*(B-1)
        if s>=9:assert negative(A,B,C)==(True,2)
        verify_graph(A,B,C,[m]+[m+1]*(s-1),[[] for _ in range(s)],[None]+[0]*(s-1))
        count+=1
    print('second star family',count,'formula/graph samples')
    print('PASS')
