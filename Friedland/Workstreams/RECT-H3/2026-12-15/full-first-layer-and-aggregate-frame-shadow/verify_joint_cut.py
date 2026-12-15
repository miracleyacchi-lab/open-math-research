"""Finite arithmetic regression of the joint derivative/lattice gate.
Not a tangent-rank computation and not a proof outside the finite list.
"""
from fractions import Fraction as Q

def test(a,b,c):
    N,L=a*b,a+b-2
    assert 4<=a<=b<c<(a-1)*(b-1)
    r=(N*c+L+c-1)//(L+c)
    E=N-r
    K=next(k for k in range(1,a+1) if k*(a+b-k)>r)
    A=a>=6 and 4*b*(a-2)>a*(12*a-1) and c>=2*L
    B=a>=10 and b>=3*a and c>L and r*(b-a-Q(b,a))>E*(L-2)+Q(5*N,4)
    if not (A or B):
        return (0,0,0)
    high=L-2
    gate=(2*K-1)*(r-high)>2*N-4
    assert gate
    low=(r+K)*(Q(1,a)+Q(1,b))-2-Q(r-3,a*K)
    first=low-a>Q(b,a)+Q(N,4*r)
    second=r*(b-a-Q(b,a))>E*high+Q(5*N,4)
    assert first and second
    old=(2*K-1)*(r-high)>(high+1)*N-4
    return (1,high,int(not old))

formats=indices=stronger=0
for a in (6,7,8,10,13,31,40,101,257,1000):
    for b in sorted({3*a,4*a,5*a,8*a,100*a,300*a,a*a}):
        L=a+b-2
        for c in sorted({L+1, L+L//3, 2*L, 3*L, (a-1)*(b-1)-2}):
            if not b<c<(a-1)*(b-1):
                continue
            n,v,f=test(a,b,c)
            formats+=n
            indices+=v
            stronger+=f
print("formats",formats,"indices covered by envelope",indices,
      "outside degree-only high-end gate",stronger)
