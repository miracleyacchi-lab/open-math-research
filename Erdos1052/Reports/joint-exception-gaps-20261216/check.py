from fractions import Fraction as F
from itertools import product

# Finite synthetic chains, not prime or UPN claims: exact tail/continuation identities.
n=0
for p0, ms in product(range(3,16,2), product((2,4,6,10), repeat=4)):
    ps=[p0]
    M=1
    f=F(p0+1,p0)
    for m in ms:
        M*=m; ps.append(m*ps[-1]-1); p=ps[-1]; f*=F(p+1,p)
        assert f==F((p0+1)*M,p)
    for j,p in enumerate(ps[:-1]):
        if ms[j]!=2:
            prefix=F(1)
            for z in ps[:j+1]: prefix*=F(z+1,z)
            pure=prefix*F(p,p-1)
            assert 0 < pure-f <= F(3,p-1)
            assert 0 < f-prefix <= F(12,ps[j+1]-1)
            n+=1
print('tail inequalities',n)
# Adaptive switching with integer denominators, including large gaps and boundary ties.
n=0
for r in range(1,5):
  for T,C in product((3,7,11),(1,3,10)):
    for bs in product((3,7,12,31,101,1001),repeat=r):
      ds=[min(T,b)-1 for b in bs]; Z=1
      for d in ds: Z*=d
      pending=set(range(r)); switches=0
      while True:
        j=next((j for j in sorted(pending) if bs[j]-1<=C*Z),None)
        if j is None: break
        old=Z; Z=Z//ds[j]*bs[j]; pending.remove(j); switches+=1
        assert Z<=2*C*old*old
      assert switches<=r and Z<=(2*C)**(2**r-1)*T**(r*2**r)
      assert all(bs[j]-1>C*Z for j in pending)
      n+=1
print('adaptive denominator cases',n)
# Modulus 11: both primitive root and target denominator exclusion, no assumption on parity e.
assert {pow(2,j,11) for j in range(1,11)}==set(range(1,11))
assert pow(5,5,11)==1 and all(pow(5,j,11)!=10 for j in range(5))
for p in range(3,300,2):
    if (p-1)%11:
        z=next(1+2**j*(p-1) for j in range(1,11) if (1+2**j*(p-1))%11==0)
        assert z!=11 and z%4==1
assert F(1,2)<F(3,4)**2 and F(1,5)<F(1,2)**2
print('modulus and tail constants',149)
# Actual known UPN with repeated 5 (not original H2, e=4): prefix cancellation, roots, marking.
P={3,7,11,13,19,37,79,109,157,313}
assert (1+F(1,2**18))*(1+F(1,5**4))*__import__('functools').reduce(lambda a,p:a*(1+F(1,p)),P,F(1))==2
for T in sorted(P):
    V={p for p in P if p<=T}; children={p:{q for q in P if (p+1)%q==0} for p in V}
    roots=V-set().union(*children.values()); num=1; den=1; f=F(1)
    for p in V:
        m=(p+1)//__import__('math').prod(children[p]); num*=m; f*=F(p+1,p)
    den=__import__('math').prod(roots)
    assert f==F(num,den)
    assert all(q in V for qs in children.values() for q in qs)
print('actual known-solution prefixes',len(P))
