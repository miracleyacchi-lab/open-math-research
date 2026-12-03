import json, math

def v5(n):
    t=0
    while n%5==0:
        t+=1; n//=5
    return t,n

def budget(b,K):
    B=5**b
    D=sum(v for j in range(K) for v in [ilog5(2*(B+1)*2**j)])
    return D,1+(K+D+1+b-1)//b

def ilog5(n):
    r=0
    while n>=5:
        n//=5;r+=1
    return r

def accept(q,b,k):
    B=5**b
    mod=2**k
    # Compute quotient exactly modulo 2^k, dividing even B+1 before reducing.
    p=((pow(B,q,mod*(B+1))+1)//(B+1))%mod
    R=1;H=0;W=0
    while H<k:
        if p==(1<<(k-H))-1:return True
        z=p+1;h=(z&-z).bit_length()-1
        t,Rnext=v5(R+(B+1)*2**H)
        H2=H+h;W+=t
        p=(z>>h)*pow(5,-t,2**(k-H2))%(2**(k-H2))
        if (h+t)%2==0:
            return b!=1 and p==2**(k-H2)-1
        R=Rnext;H=H2
    raise AssertionError('unreachable')

def forward(b,k):
    B=5**b;mask=2**k-1;res=set();words=0
    # p0 = M*p_i-S; stopping at a crossing block imposes p_i=-1.
    def go(H,M,S,R,bad):
        nonlocal words
        words+=1;res.add((-M-S)&mask)
        if bad:return
        t,R2=v5(R+(B+1)*2**H)
        for h in range(1,k-H):
            bad2=(h+t)%2==0
            if bad2 and b==1:continue
            go(H+h,M*2**h*5**t,S+M,R2,bad2)
    go(0,1,0,1,False)
    return words,res

def primes(n):
    a=bytearray(b'\1')*n;a[:2]=b'\0\0'
    for j in range(2,math.isqrt(n-1)+1):
        if a[j]:a[j*j:n:j]=b'\0'*len(range(j*j,n,j))
    return [i for i,v in enumerate(a) if v]

def fib(n):
    a,b=0,1
    for _ in range(n):a,b=b,a+b
    return a

def main():
    rows=[]
    for m in (10,12,14,16,18):
        ps=primes(2**m)
        for b in (1,2,4):
            k=m+1+(b.bit_length()-1);K=k+3
            D,qmin=budget(b,K)
            words,res=forward(b,k)
            cap=fib(k+1)*(1 if b==1 else 2)
            assert words<=cap
            qs=[q for q in ps if q>=max(qmin,(41+b-1)//b) and q%2 and (b!=1 or q%6==1)]
            passed=[q for q in qs if accept(q,b,k)]
            assert passed==[q for q in qs if ((pow(5**b,q,(2**k)*(5**b+1))+1)//(5**b+1))%2**k in res]
            rows.append(dict(m=m,b=b,k=k,K=K,D=D,qmin=qmin,words=words,residues=len(res),fibcap=cap,eligible=len(qs),passed=len(passed),first=passed[:10]))
    print(json.dumps(rows,indent=2))
if __name__=='__main__':main()
