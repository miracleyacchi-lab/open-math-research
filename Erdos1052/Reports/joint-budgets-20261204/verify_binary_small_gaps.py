"""Integer paths for d=a-2h up to four, independent of primality testing software."""
from math import isqrt

def prime(p):
    return p >= 2 and all(p%j for j in range(2,isqrt(p)+1))

divisors = tuple(i for i in range(3,10000,2) if prime(i))

def search(d):
    t=2**d
    Q_limit=8*t//3
    max_steps=Q_limit.bit_length()-1
    cap=9*t*t
    h_limit=(2*t*cap**(1+max_steps)).bit_length()
    rows=[]
    for h in range(3,h_limit+1):
        a,x=2*h+d,2**h
        for S in range(1,2*t+1,2):
            p=S*x-1
            for Q in range(1,Q_limit+1):
                A,rem=divmod(t*x+Q,S)
                B=Q*x-A-1
                if rem or not 0 <= B < A:
                    continue
                def climb(coef, intercept, path):
                    if intercept==0:
                        if coef%2 and coef<cap:
                            assert coef*path[-1] == 2**a+1
                            rows.append((a,h,path,coef))
                        return
                    for m in range(2,cap,2):
                        new,rem=divmod(coef,m)
                        after=intercept-new
                        if not rem and 0 <= after < new:
                            climb(new,after,(*path,m*path[-1]-1))
                climb(A,B,(p,))
    survivors=[row for row in rows if not any(
        label != q and label % q == 0 for label in row[2] for q in divisors)]
    print('d h-limit integer-paths survivors',d,h_limit,len(rows),survivors)
    return len(rows),survivors

for d,wanted_count in enumerate((2,3,6,11),start=1):
    count,good=search(d)
    assert count==wanted_count
    assert good==([(10,3,(7,41),25)] if d==4 else [])
    assert all(prime(p) for row in good for p in row[2])
