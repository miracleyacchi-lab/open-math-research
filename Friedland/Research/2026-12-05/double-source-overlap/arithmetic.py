from itertools import product

def family(n):
    m=8*n; a=32*n+2; b=22*n+4; c=34*n+12; r=(16*n+1)*(17*n+6)
    h=u=2*n; v=1; T=2*m+1
    d=(a-m)*(b-m)-(r-m); f=(a-m-1)*(b-m-1)-(r-m-1)
    assert 3<=b<=a<=c<=(a-1)*(b-1)
    assert r*(a+b+c-2)==a*b*c and d+f==2*m*m
    assert (d,f)==(64*n*n+19*n+2,64*n*n-19*n-2)
    assert a>=m+1+u+T and b>=T-h+v+m+1 and u*v>=h
    assert h<=m and r>=2*T and c%2==0
    for M in (m,m+1):
        assert max(0,M-1-m+h)+max(0,M-2-m+h)<=M-1
    assert d>=T*h-m and f>=T*h-3*m-1
    if n>=2: assert b<T+m+1 and b<T+m+2
    return b,a,c,r

if __name__=='__main__':
    for n in range(1,10001):family(n)
    print('PASS 10000 arithmetic family instances, not a universal proof by enumeration')
    for n in (1,2,3):print(n,family(n))
    # Exhaustive small comparison of lower-bound criterion with integer row allocations.
    count=0
    for t0,t1 in product(range(1,5),repeat=2):
        for h in range(1,min(t0,t1)+1):
            for L0,L1 in product(range(5),repeat=2):
                lows=[[max(0,L-t0+h),max(0,L-t1+h)] for L in (L0,L1)]
                for e0 in range(L0+L1+1):
                    e1=L0+L1-e0
                    predicted=all(sum(z)<=L for z,L in zip(lows,(L0,L1))) and lows[0][0]+lows[1][0]<=e0 and lows[0][1]+lows[1][1]<=e1
                    actual=any(x0+x1==e0 and L0-x0+L1-x1==e1 and L0-x0<=t0-h and x0<=t1-h and L1-x1<=t0-h and x1<=t1-h for x0 in range(L0+1) for x1 in range(L1+1))
                    assert predicted==actual;count+=1
    print('PASS',count,'exhaustive small pivot budgets')
