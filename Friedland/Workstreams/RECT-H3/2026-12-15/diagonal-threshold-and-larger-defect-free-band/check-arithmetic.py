from fractions import Fraction as Q
A=10**6; x=1000
frac=Q
assert Q(101,100)*Q(201,100)/100<Q(21,1000)
assert 1/(1+Q(201,100)/(100*x))>Q(999,1000)
assert Q(101,100)/(100-Q(201,100)/x)<Q(102,10000)
assert Q(102,10000)+Q(1,x)==Q(112,10000)
assert 2*Q(201,100)*Q(112,10000)*3==Q(135072,10**6)
assert 64*Q(102,10000)<Q(2,3)
assert Q(2,3)*Q(112,10000)<Q(747,10**5)
assert Q(4,5)-Q(1,A)-Q(747,10**5)>Q(79,100)
assert Q(2988,10**5)+Q(2,A)<Q(151,10000)*(2-Q(2,A))
assert Q(151,10000)+Q(201,100)/(Q(999,1000)*A)<Q(2,100)
assert (Q(2988,10**5)+Q(2,A))/(Q(98,100)*(2-Q(2,A)))<Q(16,1000)
assert Q(2,3)*(1+Q(16,1000))<Q(678,1000)
assert (Q(2712,1000)+Q(2,x))/(Q(98,100)*(2-Q(2,A)))<Q(1386,1000)
assert Q(1386,1000)*Q(2,3)==Q(924,1000)
from math import gcd
for t in range(7,408,2):
    a=3*t+1; L=6*t*t+2; b=L+2-a; c=2*L
    s=t-1; J=t*t-1; W=s*(s-1); E=t*L-J; r=2*E
    f=lambda k:k*(L-k+1)
    assert 4<=a<=b<c<(a-1)*(b-1)
    assert a*b==3*E and r*(L+c)==a*b*c
    assert f(s)<E<f(t)
    assert divmod(L,J)==(6,8) and J%2==0 and J-8<=6*W
    assert gcd(L,J)==8<J-W and c-(t*c-r)<6*(t*c-r)
print("14 exact band bounds and 201 integer family substitutions passed.")
