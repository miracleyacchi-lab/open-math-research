from math import gcd

def v2(n):
    assert n>0
    return (n&-n).bit_length()-1

def v2_alt(n):
    a=0
    while n%2==0:
        a+=1; n//=2
    return a

# First implementation: quotient and successive exact halving.
count=0
for m in range(3,81):
    x=2**m
    for t in range(3,32,2):
        q=(x**t+1)//(x+1)
        assert (x+1)*q==x**t+1 and v2(q-1)==m
        p=q
        for j in range(m-1):
            assert v2(p+1)==1
            p=(p+1)//2
        assert v2(p+1)==m+1
        assert (p+1)//2**(m+1)==(x**(t-2)+1)//(x+1)
        count+=1
print('quotient/iterated descent:',count)
# Independent: alternating polynomial, direct labels, divisibility of Q3.
count2=0
for m in range(3,81):
    x=2**m
    for t in range(3,32,2):
        q=sum((-1)**i*x**i for i in range(t))
        r=sum((-1)**i*x**i for i in range(t-2))
        assert v2_alt(q-1)==m and q-1+x==x*x*r
        for j in range(m):
            p=1+(q-1)//2**j
            assert v2_alt(p+1)==(1 if j<m-1 else m+1)
        count2+=1
    q=x*x-x+1
    if m%2: assert q%3==0 and q>3
    elif m%5==0:
        y=2**(m//5); d=y*y-y+1
        assert 1<d<q and q%d==0
    else:
        witnesses=[s for s in range(1,m+1) if (1+2**s*(x-1))%11==0]
        assert witnesses and all(1+2**s*(x-1)>11 for s in witnesses)
print('polynomial/direct descent and Q3 obstruction:',count2)
# General residue sieve: compare modular recurrence and exact gcd/division.
assert len({pow(2,i,11) for i in range(10)})==10
for residue in range(1,11):
    assert sum((1+residue*pow(2,i,11))%11==0 for i in range(10))==1
print('mod-11 permutation: 10 nonzero residues')
# Odd 5-source: exact quotient with independent modular identity and v2.
count3=0
for m in range(1,17):
    for t in range(3,1026,2):
        if m%5==0 or t%5==1 or v2(m)+v2(t-1)<9: continue
        x=5**m; q=(x**t+1)//(x+1)
        assert q%5==1 and q%11!=1
        assert v2(q-1)==1+v2(m)+v2(t-1)>=10
        assert q-1>11*512
        ps=[1+(q-1)//2**j for j in range(10)]
        assert any(p%11==0 and p>11 for p in ps)
        assert all(p%5==1 for p in ps)
        # Independent quotient modulo 11, since x+1 is a unit there.
        assert (pow(5,m*t,11)+1)*pow((pow(5,m,11)+1)%11,-1,11)%11==q%11
        assert v2_alt(q-1)==1+v2_alt(m)+v2_alt(t-1)
        count3+=1
print('five-source two independent residue/valuation tests:',count3)
print('PASS; arithmetic regression, not a search for UPNs')
