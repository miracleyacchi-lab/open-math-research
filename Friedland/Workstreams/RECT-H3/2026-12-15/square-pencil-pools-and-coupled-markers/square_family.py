from gate import fmt,negative
from math import gcd
def star(A,B,C,details=False):
    L,s,R,m,q,*_=fmt(A,B,C)
    if not (A%2==0 and A>=6 and B>=5 and L<C<(A-1)*(B-1) and m==B and 0<q<s):return
    M=B+1;los=s-q;k=B-1
    if k*(C-M)>2*(R-M):return
    delta=max(0,B*(C-B)-2*(R-B));H=(delta+M-1)//M
    if los*H>q:return
    return (R,los,H,delta,q) if details else True

def newfamily(B,s):
    k=B-1;M=B+1;j=(k-1)//2;rho=2 if k%4==0 else 0
    if (4*(s-1)-2*j-rho)%k:return
    A=2*s;R=s*M-j
    num=2*R+(k-2)*M-rho
    assert num%k==0
    C=num//k
    return A,B,C,R,j,rho

def checkfamily(A,B,C,R,j,rho):
    assert 4<=B<A<C<(A-1)*(B-1)
    L=A+B-2;s=A//2;E=A*B-R;k=B-1
    assert L<C and (R-1)*(L+C)<A*B*C<=R*(L+C)
    r,los,H,delta,q=star(A,B,C,True)
    assert r==R and los==j and delta==C-3-rho
    assert j*H<=q and k*(C-B-1)==2*(R-B-1)-rho
    assert j*(L-j+1)<=E<(j+1)*(L-j) and E>j*L
    return H,delta,q

if __name__=='__main__':
    from random import Random
    rng=Random(42);count=0;out=[]
    for B in list(range(5,201))+[1001,1002,1003,1004,1000001]:
        k=B-1;j=(k-1)//2;rho=2 if k%4==0 else 0
        gg=gcd(4,k);assert (2*j+rho)%gg==0
        kk=k//gg;rr=(1+(2*j+rho)//gg*pow(4//gg,-1,kk))%kk if kk>1 else 0
        for i in range(300):
            s=2*k**2+rng.randrange(0,10**7)+rr
            s+= (rr-s)%kk
            v=newfamily(B,s);assert v
            checkfamily(*v);count+=1
        # small explicit feasible family instances for comparisons
        z=[]
        for s in range(max(3,B//2),max(3,B//2)+3000):
            v=newfamily(B,s)
            if v is None:continue
            A,_,C,R,j,rho=v
            if 4<=B<A<C<(A-1)*(B-1) and A+B-2<C and star(A,B,C) and fmt(A,B,C)[2]==R:
                E=A*B-R;L=A+B-2
                if j*(L-j+1)<=E<(j+1)*(L-j) and E>j*L:
                    z.append((v,checkfamily(*v)));break
        if B<=20:out.extend(z)
    print('family arithmetic',count,'PASS')
    print('small exact instances',out)
    n=0
    for A in range(6,160,2):
        for B in range(5,41):
            for C in range(A+B-1,min((A-1)*(B-1),5*A)):
                v=star(A,B,C,True)
                if v:n+=1
    print('general star gate finite box',n,'PASS')
