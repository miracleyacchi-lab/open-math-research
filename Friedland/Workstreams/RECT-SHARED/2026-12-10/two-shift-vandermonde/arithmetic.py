"""Finite integer controls; the unbounded proof is in PROOF.md."""
from shift import shift_gate
from scan import gates

nfmt=old=shift=overlap=add=perfect=perfect_add=0
for b in range(5,301):
    for c in range(b+1,2*b-2):
        r,p,q,u,v,H,A,B,C,D=gates(b,c)
        G=A or B or u*v<=r; F,_=shift_gate(b,c,r)
        nfmt+=1;old+=G;shift+=F;overlap+=F and G;add+=F and not G
        if r*(b+c+1)==3*b*c:
            perfect+=1;perfect_add+=F and not G
print('formats',nfmt,'previous two gates',old,'two-shift',shift,'overlap',overlap,'additional',add,'union',old+add,'perfect formats',perfect,'perfect additional',perfect_add)
count=0
for s in range(2,101):
    for b in (200*s*s,200*s*s+1,200*s*s+100,200*s*s+101,10**8,10**8+1):
        if s%2==0 or (b+(s-1)//2)%2==1:
            assert shift_gate(b,b+s)[0],(b,s)
            count+=1
for n in range(2,1001):
    b=(3*n-2)*(2*n+1);c=(3*n+2)*(2*n-1);r=9*n*n-4
    assert r*(b+c+1)==3*b*c and 5<=b<c<2*(b-1)
    assert shift_gate(b,c,r)[0]
print('fixed-gap arithmetic',count,'perfect-family arithmetic',999)
