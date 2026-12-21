from itertools import permutations
import sys
def ceil(n,d): return (n+d-1)//d
def expected(a,b,c): return ceil(a*b*c,a+b+c-2)
def pencil(a,b,c,r):
    if c%2: return False
    t=min(a,r//(c//2))
    return 3<=t and 2*a*b<=2*r+t*(a+b-2)
def matching(a,b,c,r):
    return a*b<=r+min(a//2,b//2,r//c)*(a+b-2)
def spare(a,b,c,r):
    return b*c<=r+(r//a)*(b+c-2)
def scan(bmax=349):
    for b in range(16,bmax+1):
        for a in range(8,b+1):
            L=a+b-2
            U=(a-1)*(b-1)
            for E in range(max(L+1,3*b//2+1),2*L+1):
                R=a*b-E
                if R<=0:continue
                c=min(U-1,R*L//E)
                if not (b<c and L+4<c and E<c and expected(a,b,c)==R):continue
                f=E-L
                if b>=350 and 2*b<E and 4*E<5*L and L+2*f<f*f:continue
                orders=[(a,b,c),(a,c,b),(b,c,a)]
                if any(pencil(*o,R) or matching(*o,R) for o in orders):continue
                if spare(a,b,c,R) or spare(b,a,c,R):continue
                for k in range(3,(a+2)//2):
                    n=k-3; B=b-k; T=B//3
                    if not (3+2*n<a and k<=T and (a-1)*k<=(a-(3+2*n))*T and 2*B<=E<=3*B and 2*k+E<2*L):continue
                    if E*(c*L+f*(c-L))<=k*f*L*(c-L):
                        yield a,b,c,R,E,L,k,n,B
                        break
if __name__=='__main__':
    for i,x in enumerate(scan()):
        print(*x)
        if i>=79:break
