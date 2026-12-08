from math import gcd, isqrt, prod
import json, random
r=random.Random(1052)
counts={'short_relation':0,'small_branch_constants':0,'large_branch_constants':0,'grouped_arbitrary_bases':0,'full_even_source_rows':0,'full_even_sources':0}
# Independent method: minimize distance of uw to a multiple of e by testing u.
for _ in range(10000):
    e=r.randrange(41,501); C=2*r.randrange(1,100000); w=r.randrange(0,501)
    m=gcd(5**e+1,C*5**w-1)
    if m==1:continue
    b=1
    while 5**b<C:b+=1
    if 4*b>=e:continue
    q=next(j for j in range(1,e+1) if j*j*b>=e)
    u,v,d=min(((u,(u*w+e//2)//e,u*w-e*((u*w+e//2)//e)) for u in range(1,q+1)),key=lambda x:abs(x[2]))
    assert q*abs(d)<e
    assert (C**u*5**max(d,0)-(-1)**(v%2)*5**max(-d,0))%m==0
    assert C**u*5**max(d,0)!=(-1)**(v%2)*5**max(-d,0)
    counts['short_relation']+=1
for e in range(41,1001):
    for b in range(1,501):
        assert 24*(5*e-4)>117*e
        if 4*b>=e:
            assert 9*e*e<64*e*b
            counts['large_branch_constants']+=1
        else:
            q=isqrt((e-1)//b)+1
            L=q*b+e//q+1
            assert 9*L*L<64*e*b
            counts['small_branch_constants']+=1
for q in (3,5,7,11,13,17):
    for e in range(1,31):
        for C in range(2,81,2):
            for w in range(0,11):
                m=gcd(q**e+1,C*q**w-1)
                if m>1:
                    assert pow(C,2*e,m)==1
                    counts['grouped_arbitrary_bases']+=1
# Actual source factorizations, primality checked independently by trial division.
# These are local source rows, not compatible complete forests or H2 solutions.
for e,ps in [(42,[13,601,2521,234750601,24587411156281]),(50,[13,41,9161,239201,89620825374601,424256201])]:
    assert 2*prod(ps)==5**e+1 and len(set(ps))==len(ps)
    Jall=1; leafprod=1
    for p in ps:
        assert p>2 and p%2 and all(p%d for d in range(3,isqrt(p)+1,2))
        assert (p+1)%4==2
        J=(p+1)//2;w=0
        while J%5==0:J//=5;w+=1
        if J==1:
            assert w%2==0
            leafprod*=p
        else:
            Jall*=J
        counts['full_even_source_rows']+=1
    assert (2**e-1)%leafprod==0
    # A stronger sufficient integer test of e < 25(log2 Jall)^2.
    assert e<25*(Jall.bit_length()-1)**2
    counts['full_even_sources']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
