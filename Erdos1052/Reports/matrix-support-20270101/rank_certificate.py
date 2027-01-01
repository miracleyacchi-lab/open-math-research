"""Certificate for rank at least ten when 3 does not divide n."""
from math import prod, isqrt
from fractions import Fraction
R,T,W=9,65536,10**14
sieve=bytearray([1])*(T+1)
for d in range(2,isqrt(T)+1):
    if sieve[d]:
        for j in range(d*d,T+1,d):
            sieve[j]=0
ps=[p for p in range(5,T+1) if sieve[p]]
for a in range(2,15,2):
    assert (1+Fraction(1,2**a))*prod(1+Fraction(1,6*i+1) for i in range(1,a+2))<2
assert Fraction(693,1000)+Fraction(1,2**16)<sum(Fraction(2,(2*j+1)*3**(2*j+1)) for j in range(6))
good=set()
for p in ps:
    v=p
    while v<T:
        if v%3==1:good.add(v)
        v*=p
def prove(J,i,weight):
    global nodes,high
    nodes+=1
    z=ps[i]
    big=weight
    for p in ps[i:i+R-len(J)]:
        big=(big*p+p-2)//(p-1)
    loss=0
    def visit(m,k):
        nonlocal loss
        if k<len(J):
            p=J[k]
            while m<=T:
                visit(m,k+1)
                m*=p
            return
        d=1
        while m*d<=T and (m*d-1 not in good or any(d%p==0 for p in J)):
            d+=2
        # Alternating Taylor upper bound for log(1+1/v)
        v=min(T,m*d-1)
        b=6*v**3
        loss+=W//m-(W*(6*v*v-3*v+2)+b-1)//b
    m=2
    while m<=T:
        visit(m,0)
        m*=2
    bound=weight+(weight+T-1)//T-loss+((big-weight)*2*z+2*z-2)//(2*z-1)
    if bound*1000<693*W:
        high=max(high,bound)
        return True
    if len(J)>=R or i>=35:
        print("fail",J,i,bound/W)
        return False
    return prove(J+[z],i+1,(weight*z+z-2)//(z-1)) and prove(J,i+1,weight)
nodes=high=0
assert prove([],0,W)
print("nodes",nodes,"upper numerator",high,"scale",W)
