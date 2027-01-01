"""Python 3 standard library. Enumerate all two-by-two collisions with w<=10**8."""
from math import gcd,isqrt
def primepower(x):
    if x<2:return False
    for p in range(2,isqrt(x)+1):
        if x%p==0:
            while x%p==0:x//=p
            return x==1
    return True

def divisors(x):
    for a in range(1,isqrt(x)+1):
        if x%a==0:
            yield a
            if a*a!=x:yield x//a
def search(B):
    if B>=3:yield 2,9,3,4,3,'both'
    for q in range(2,isqrt(B)+1):
        if any(q%i==0 for i in range(2,isqrt(q)+1)):continue
        w=q*q
        while w<=B:
            Q=q
            while Q<=w:
                y=Q*w
                for z in divisors(w+1):
                    if z<=1:continue
                    c=(w+1)//z
                    x,r=divmod(y+1,(c+1)*Q-1)
                    if not r and x<min(w,z) and max(w,z)<y and gcd(x,z)==1 and primepower(x) and primepower(z):
                        yield x,y,w,z,Q,'one'
                for P in divisors(w+1):
                    if not 1<P<Q:continue
                    x,r=divmod(Q*(P-1)*(w+1),P*(Q-1))
                    x-=1
                    z=P*x
                    if not r and x<min(w,z) and max(w,z)<y and primepower(x) and primepower(z) and gcd(x,w)==1:
                        yield x,y,w,z,Q,'both'
                Q*=q
            w*=q
if __name__=='__main__':
    rows=list(search(10**8))
    for x,y,w,z,Q,kind in rows:
        assert gcd(x,y)==gcd(w,z)==1 and len({x,y,w,z})==4
        assert (x+1)*(y+1)*w*z==(w+1)*(z+1)*x*y
        print(x,y,w,z,Q,kind)
    print('count',len(rows))

    assert len(rows)==6
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'general-cut-20270101'))
    from search import solve,sigma
    hits=[]
    for x,y,w,z,Q,kind in rows:
        if x*y%2 or w*z%2:continue
        core=min(x*y,w*z,key=lambda n:n&-n)
        other=x*y*w*z//core
        # Search a side that has an even core. For (2,9) choose (3,4).
        if (x,y)==(2,9):core,other=12,18
        ans,nodes=solve(core)
        print('core',core,'nodes',nodes,'answers',ans)
        for n in ans:
            g=n//core
            if gcd(g,other)>1:continue
            assert sigma(n)==2*n and sigma(g*other)==2*g*other
            hits.append(tuple(sorted([n,g*other])))
    assert hits==[(60,90)]
    print('verified',hits)
