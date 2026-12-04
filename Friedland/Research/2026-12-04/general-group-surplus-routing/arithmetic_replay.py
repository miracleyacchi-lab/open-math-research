# Standalone arithmetic replay, no geometry certification.
from math import gcd,isqrt
def pref(N,m):
    k,j=divmod(N,m-1)
    return k*m*(m-1)+j*(2*m-j-1)
def step(N,m,d):
    lo=N+1;hi=N+(d+1)//2
    target=pref(N,m)+d
    while lo<hi:
        mid=(lo+hi)//2
        if pref(mid,m)>=target:hi=mid
        else:lo=mid+1
    return lo
def greedy(m,d,e):
    N=L=0;seen={};i=0;w=m-1
    while i<e:
        k=N%w
        if k in seen:
            oldi,oldN=seen[k];rep=(e-i)//(i-oldi)
            if rep:N+=rep*(N-oldN);i+=rep*(i-oldi);continue
        else:seen[k]=(i,N)
        end=step(N,m,d);L=max(L,(end-1)//w-N//w+1);N=end;i+=1
    return N,L
def criterion(a,b,c):
    h=a+b-2;r=(a*b*c+h+c-1)//(h+c)
    m,q=divmod(r,c);d=(a-m)*(b-m)-(r-m)
    if m<2 or m+1>a or d<=0 or not c<=r<=a*b-h:return None
    if q and d-h+2*m>0:return None
    s=max(0,min(h//d-1,(a-1)//m-1)) if q else 0
    e=max(0,c-(s+1)*q)
    N,L=greedy(m,d,e)
    if e and (N>c*(m-1) or L>((a-m)//m)*((b-m)//m) or c<L+m-1):return None
    return s,e,N,L
if __name__=='__main__':
    assert criterion(13,25,42)==(1,28,126,2)
    for m in range(2,151):
        C=m*(m-1);P={pref(j,m) for j in range(m-1)}
        for g in range(1,C+1):
            if C%g:continue
            n=C//g
            valid=all(k*g in P for k in range(n))
            assert valid==(n==1 or (n==2 and isqrt(2*C+1)**2==2*C+1))
            assert (greedy(m,g,n)[0]==m-1)==valid
    print('Arithmetic replay PASS')
