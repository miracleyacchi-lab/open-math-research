from itertools import product
count=returns=0
for m,n,r,s in product((2,4,10,50),(2,8,20),range(1,5),range(1,5)):
    y=11
    for _ in range(s):
        for _ in range(r):y=m*y-1
        y=n*y-1
    A=n*m**r;B=n*sum(m**j for j in range(r))+1
    assert y==A**s*11-B*sum(A**j for j in range(s));count+=1
    for p in (3,7,11,13,17):
        y=0
        for t in range(1,p+1):
            for _ in range(r):y=(m*y-1)%p
            y=(n*y-1)%p
            if not y:break
        assert not y;returns+=1
gaps=0
for k,d in product(range(40),range(1,101)):
    v=16*(k+1)*d
    assert d*(4*k+2+4*v)<v*v
    for m in (1,7,49):
        u=8*(k+1)*m*d
        assert (4*k+2)*m*d<u
    gaps+=4
print(f'nested={count} returns={returns} gap_bounds={gaps}')
