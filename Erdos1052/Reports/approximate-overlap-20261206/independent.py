# Independent integer-only arithmetic regression for the product certificate.
from random import Random
import json
rng=Random(20261206)
count=0; square=0; strict=0; near=0; sharp_boundary=0
for _ in range(30000):
    r,u,c,j=[rng.randint(1,100) for _ in range(4)]
    z=c*j+rng.randrange(100)
    # eta=A/B, xi=C/D, exact rational inputs without Fraction.
    A,B,C,D=[rng.randint(1,1000) for _ in range(4)]
    if r*c*A<B or 2*u*r*j*C<=D:continue
    assert 2*u*r*r*(z+1)*A*C>B*D
    count+=1
    # theta=M/N, chosen large enough for eta<=2theta and xi<=7theta.
    M,N=(A,2*B) if 7*A*D>=2*C*B else (C,7*D)
    assert A*N<=2*M*B and C*N<=7*M*D
    assert 56*u*r*r*z*M*M>N*N
    square+=1
    if 2*u*r*j*C>D:strict+=1
# Exact near-threshold controls: eta=1/(r*c), xi=(L+1)/(2*u*r*j*L).
# Take z+1=c*j, so (1) is exactly 1+1/L, and at xi=1/(2urj) exactly 1.
for _ in range(20000):
    r,u,c,j,L=[rng.randint(2,1000) for _ in range(5)]
    z=c*j-1; A,B=1,r*c; C,D=L+1,2*u*r*j*L
    assert r*c*A==B and 2*u*r*j*C>D
    assert 2*u*r*r*(z+1)*A*C*L==B*D*(L+1)
    near+=1
    assert 2*u*r*r*(z+1)*A*L==B*D
    sharp_boundary+=1
print(json.dumps(dict(product_cases=count,square_cases=square,strict_cases=strict,near_threshold_cases=near,exact_boundary_controls=sharp_boundary),sort_keys=True,indent=2))
