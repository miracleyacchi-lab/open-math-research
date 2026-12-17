from math import gcd, isqrt

def pow2(n):
    return n>0 and n&(n-1)==0

def oddpart(n):
    return n//(n&-n)

def factor(n):
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1
            n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=out.get(n,0)+1
    return out

def t(x,m):
    a,b=0,1
    for _ in range(1,m): a,b=b,(x-2)*b-a+1
    return b

def check_unique(x,m):
    k=2*t(x,m)-1; N=x*k*(k+1); n=N-1
    pairs=[]
    for a in range(3,isqrt(n)+1,2):
        if n%a:continue
        b=n//a
        if (a+b)**2%((a+1)*(b+1))==0:pairs.append((a,b))
    assert len(pairs)==1,(x,m,pairs)
    print('unique',x,m,n,pairs)

count=0
for x in range(5,201):
    c=x-2
    L=[0,1]; C=[2,c]
    for r in range(2,62):
        L.append(c*L[-1]-L[-2]);C.append(c*C[-1]-C[-2])
    for r in range(4,61):
        if r%2:
            s=(r-1)//2; A=L[s+1]+L[s];B=L[s+1]-L[s]
            assert L[r]==A*B and gcd(A,B)<=2
            assert not pow2(A) and not pow2(B)
        else:
            s=r//2;A=L[s];B=C[s]
            assert L[r]==A*B and gcd(A,B)<=2
            assert not pow2(B)
            assert pow2(A)==((r==4 and pow2(c)) or (r==6 and x==5))
        if not ((r==4 and pow2(c)) or (r==6 and x==5)):
            assert oddpart(A)>1 and oddpart(B)>1 and gcd(oddpart(A),oddpart(B))==1
        count+=1
print('even-factor diagnostics',count)
for x,m in [(6,8),(18,8),(9,5),(9,6)]:
    f=factor(t(x,m));print('t has >=3 odd primes',x,m,t(x,m),f)
    assert len([p for p in f if p!=2])>=3
for x,m in [(5,11),(5,12)]:
    v=t(x,m); k=2*v-1;assert gcd(x,v*k)==1
    print('parameter contributes extra odd prime',x,m)
for x,m in [(5,5),(5,6),(7,6)]:check_unique(x,m)
print('PASS')
