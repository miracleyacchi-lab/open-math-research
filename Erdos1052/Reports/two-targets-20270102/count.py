"""Bounds for the number of simple senders with unlimited other senders."""
from parents import F, Y, T, coeff, multipliers, odd_prime, remainder
from pair import U,GAP
from functools import cache
L0=8192
T0=2**29
@cache
def poss(x):
    return pow(2,x-1,x)==1
@cache
def ks(R):
    return sorted(multipliers(R,L0))
@cache
def W0(q,R,j=5):
    if not j:return F(2,q-1)
    best=F(2,L0*q-2)
    for k in ks(R):
        if F(2,k*q-2)<=best:break
        if poss(k*q-1):
            best=max(best,W0(k*q-1,R,j-1))
    return F(1,q)+best
def cost_u(U,R):
    C=F(0)
    for q in U:
        x=F(2,L0*q-2)
        for k in ks(R):
            if q*k<=4097:continue
            if F(2,q*k-2)<=x:break
            if poss(q*k-1):x=max(x,W0(q*k-1,R))
        for z in U:
            if z!=q:
                for k in ks(R):
                    if k*z>L0:break
                    if poss(q*k*z-1):x=max(x,W0(q*k*z-1,R))
        C+=x
    return C
def run(R,U,gap,required):
 c=coeff(R)[0]
 L=F(0)
 K=[]
 for t in multipliers(R,T0):
    c-=F(1,t)
    if t<=4097 or not poss(t-1):continue
    if (t%31==0 or t%61==0) and t<=T and odd_prime(t-1):K.append(t-1)
    else:L+=W0(t-1,R)
 sec=cost_u(U,R)+L+2*(1+F(2,T0))*c+F(2,2**18)+F(1,2**58)+sum(F(1,q**(7 if q in (31,61) else 3)) for q in R)
 A=gap+gap**2/2-sec
 def mx(p):
    l=coeff(R)[0]-sum(F(1,t) for t in ks(R))
    return F(1,p**3)+(2*l+remainder(Y,coeff(R)[0],F(1,400)))/(p-1)+sum(W0(t*p-1,R) for t in ks(R) if poss(t*p-1))
 E=sum(mx(p) for p in K)
 B=sorted([(max(F(0),W0(p,R)-mx(p)),p) for p in K],reverse=True)
 margins = [A-E-sum(x for x,y in B[:i]) for i in range(4)]
 print("required",required,"candidates",len(K),"margins x1e9",
       *(v*10**9//1 for v in margins),flush=True)
 assert margins[required-1]>0
 for q in (31,61):
    vals=[next(i-1 for i in range(1,20) if (p+1)%q**i) for p in K]
    print("q,max,sum",q,max(vals),sum(vals))
    assert max(vals) <= (4 if q==31 else 3)
 print("candidate list",*sorted(K))
 assert 7687 in K
 if required == 3:
    assert 7873 in K

if __name__=='__main__':
 run((31,61),U,GAP,2)
 run((31,61,127),U,GAP,1)
 run((31,61,127,3967),U[:-1],1-(1-GAP)*F(3967,3968),3)
 print("OK")
