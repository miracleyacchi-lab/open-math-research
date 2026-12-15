from fractions import Fraction as F
from itertools import product
def f(x): return F(str(x))
x=F(11,10)
assert 50*x/(50*x+2)>f(.964)
assert f(.003)*x-f(.00172)>f(1.037)/(f(1.998)*1000)
assert f(.003)*x> f(.002)*(1+f(.046)/x)
assert f(.4995)-f(.046)-f(.2)>f(.253)
assert (f(.045))**5*1000**3>120
assert f(.253)/6>2/(50-2/x)
assert (1+f(.043)/x)*f(.18)/f(1.998)<f(.095)
assert f(.5)*f(.405)>f(1.043)*f(.18)
assert (f(2.75)*2*f(2.086)/f(.964))**5 < (f(.19))**5*1000**3
assert (F(39,40)**2)/40>F(1,43)
assert F(34,40)+(12/F(39,40)**2+4)/160<1
assert F(49,50)**2/50>F(1,53)
def color(n):
    N=n*(n+1)//2
    values={(0,0)}
    for i in range(1,n+1):
        values |= {(x+i,y) for x,y in values}|{(x,y+i) for x,y in values}
    allowed={tuple(sorted((x,y,N-x-y))) for x,y in values}
    all3={(x,y,N-x-y) for x in range(N//3+1) for y in range(x,(N-x)//2+1)}
    assert all3-allowed=={(1,1,N-2),(2,2,N-4)}
for n in range(5,31):color(n)
for a,b,c,s in [(224,23761,24403,110),(244,28321,29023,120),(264,33281,34043,130)]:
    L=a+b-2; ab=a*b; r=(ab*c+L+c-1)//(L+c); E=ab-r
    J=(s+1)*L-E; q,R=divmod(L,J)
    assert 4<=a<=b<c<(a-1)*(b-1) and s*L<E<(s+1)*(L-s)
    assert q==1 and J-R>(q+1)*s*(s-1) and R<48 and s**3/100<L<=s**3/53
    assert J<=(s//50*q+1)*(s+1-s//50)*(s-s//50)
print("Exact bounds, 26 finite three-star partition checks, and 3 strict cubic-band examples passed.")
