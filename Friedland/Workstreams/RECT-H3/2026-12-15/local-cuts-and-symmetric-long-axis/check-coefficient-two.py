from fractions import Fraction as F
q=lambda x:F(str(x))
assert (1+q(.51)/100)*(1-q(.505)/100)>1+q(.00051)/100
assert (1+q(.765)/100)*(1-q(.252)/100)>1+q(.51)/100
assert q(.999)*100/101-q(.765)>q(.22)
assert q(.999)*(q(.999)-q(.001))/2-q(.021)**2/2>q(.48)
assert q(.48)*(q(.999)-q(.144))>q(.41)
assert q(.0061)*q(7.2)+q(6.2)**2/400<q(.141)
assert q(.21)*q(4.9)>q(1.0051)
assert q(.989)*q(2.749)>q(2.666)
assert q(.4718)*q(6.1)>q(1.0051)*q(2.8)
assert q(.4718)*q(.55)*1000>q(1.0051)*10
for a,b,c1 in [(1000,100000,20000000),(1000,100000,29000000),(1200,144000,35000000),(1200,240000,96000000)]:
 L=a+b-2; N=a*b; r=(N*c1+L+c1-1)//(L+c1); E=N-r
 assert 100*a<=b and 2*b*b<=a*c1 and E>=2*L and c1<(a-1)*(b-1) and a*c1*2<9*b*b
 print(a,b,c1,r,E,L,E//L,E%L)
print("PASS numerical checks only")
