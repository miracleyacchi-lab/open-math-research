from math import isqrt

def v5(n):
    assert n
    n=abs(n); out=0
    while n%5==0: n//=5; out+=1
    return out

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def sg(n):
    return 1 if n%8 in (1,7) else -1

def half(n,sign):
    return (1<<n)+sign*(1<<((n+1)//2))+1

def audit():
    counts=[0,0,0]
    for r in range(1,401,2):
        assert (pow(2,r,3)-sg(r)*pow(2,(r+1)//2,3)+1)%3 == (1 if r%8 in (1,3) else 2)
        assert (pow(2,r,5)-sg(r)*pow(2,(r+1)//2,5)+1)%5 in (1,3)
        counts[0]+=1
    for q in filter(prime, range(3,600,2)):
        if q==5: continue
        for j in range(1,7):
            d=q**j
            if d>150000: break
            x=d//q
            def quo(s):
                a=half(d,s*sg(d)); b=half(x,s*sg(x))
                k,r=divmod(a,b); assert r==0
                return k
            B,C=quo(-1),quo(1)
            Q=(4**d+1)//(4**x+1)
            assert B>1 and B*C==Q and Q%5==q%5
            u=v5(q-1)
            assert v5(Q-1)==u
            if q%4==1:
                assert C>1 and v5(B-1)==u+1 and v5(C-1)==u
            else:
                assert B%5 in (2,3)
                if q%5 in (1,4): assert C%5 in (2,3)
            counts[1]+=1
            for m in range(2,u+2,2):
                b=min(m,u)
                t=5**m
                J=pow(t,-1,2*d)
                assert t*J-1>0 and (t*J-1)%(2*d)==0
                assert t*J>=d*(5**b-1)+1
                if m<=u: assert 25*J>24*d
                else: assert 25*J>4*d
                counts[2]+=1
    assert prime(10169) and pow(4,41,10169)==10168 and 10169%3==2
    for k in (81,121,161,201):
        assert not prime(k)
    assert 241*8**4>25**4
    print('PASS',counts)
if __name__=='__main__':
    audit()
