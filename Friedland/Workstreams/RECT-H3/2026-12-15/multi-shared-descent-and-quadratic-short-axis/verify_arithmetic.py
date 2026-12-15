"""Integer arithmetic replay; no claim of rank from these checks."""
from fractions import Fraction as F
from math import ceil
def test_short_axes():
    checked=0
    for a in list(range(4,129))+[1000,1000000]:
      for s in sorted(set(range(1,a-2)) if a<=128 else {1,2,a//3,a//2,a-4,a-3}):
       D=a+s-2
       delta=a-s-2
       for b0 in (a,a+1):
        c0=b0+s
        J=1+(-(a*(b0+c0-a+2))-1)%4
        q0=(a*(b0+c0-a+2)+J)//4
        assert J in (1,2,3,4)
        assert q0>b0+c0-2 and 4*q0==a*(b0+c0-a+2)+J
        h,z=divmod(q0,a)
        f=lambda n:max(0,(b0-n)*(c0-n)-q0+n)
        U=(a-z)*f(h)+z*f(h+1)
        assert 12*U<=4*a**3+30*a*a+3*a
        b=max(b0,ceil(F(2*a**3,3)+6*a*a))
        b+=(b0-b)%2
        assert b-b0>=2*ceil(F(U,min(J,2))) and J*(2*b+D)>=a*D*delta
        for b in (b0,b0+2,b,b+2):
          c=b+s
          S=2*b+D
          q=(a*(b+c-a+2)+J)//4
          real=F(a*b*c,S)
          assert real==F(a*(b+c-a+2),4)+F(a*D*delta,4*S)
          assert (ceil(real)==q)==(J*S>=a*D*delta)
          r_new=F(a*(b+2)*(c+2),S+4)
          assert a*b*c-q*S - (r_new-q-a)*(S+4)==J
        checked+=1
    print("Short-axis seed bounds, parity and plateau equalities:",checked)
def check_small_paired_tail():
    checked=0
    largest={}
    for a in range(4,15):
      for gap in range(1,a-2):
       for b in (a,a+1):
        c=b+gap
        J=1+(-(a*(b+c-a+2))-1)%4
        q=(a*(b+c-a+2)+J)//4
        blocks=[2]*(a//2)+[1]*(a%2)
        h=[g*q//a for g in blocks]
        needed=q-sum(h)
        for i,g in enumerate(blocks):
            if needed and (g*q)%a: h[i]+=1; needed-=1
        assert needed==0 and sum(h)==q
        U=0
        for g,k in zip(blocks,h):
            assert 0<=k<=b
            psi=g*(b*c-q)-k*(b+c-2)
            loss=((b+c-2*k) if k==1 else 0) if g==2 else k*(k-1)
            U+=max(0,psi)+loss
        lim=b+2*ceil(F(U,min(2,J)))
        assert lim<=ceil(F(a**3,2)-a*a)
        largest[a]=max(largest.get(a,0),lim)
        checked+=1
    print("Paired seed: exact a=4..14 arithmetic",checked,largest)
if __name__=="__main__":
    test_short_axes()
    check_small_paired_tail()
