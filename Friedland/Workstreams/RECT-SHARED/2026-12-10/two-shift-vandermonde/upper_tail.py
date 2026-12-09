"""Exact upper-gap arithmetic using the previously proved Hankel-Gale detector."""
from fractions import Fraction

def ceildiv(a,b):return -(-a//b)
def parameters(a,s):
    d=a-2;P,tau=divmod((a-1)*d+s,a);g,e=divmod(P,d);q=s-P
    K=(a-1)*P+tau;K1=q+(a-1)*e
    good=(e==0 or tau*K1>=(a-1)**2*e*(d-e))
    B=max(a,s+1,(P+1)*(s-d)//(a-tau)+1)
    return P,tau,g,e,q,good,B

def verify(a,s,b):
    P,tau,g,e,q,good,B=parameters(a,s)
    assert good and b>=B
    c=(a-1)*b-s;r=ceildiv(a*b*c,a+b+c-2)
    assert a<=b<c<(a-1)*(b-1) and r==(a-1)*b-P and r-c==q
    ds=[a-2]*g+([e] if e else [])
    ts=[ceildiv(z*(c+z),q+(a-1)*z) for z in ds]
    assert all(t>=1 for t in ts) and sum(ts)<=b
    ts[0]+=b-sum(ts)
    ns=[(a-1)*t-z for t,z in zip(ts,ds)]
    assert sum(ns)==r and sum(ts)==b
    assert all(z*(c+z)<=t*(q+(a-1)*z) for t,z in zip(ts,ds))
    assert all(z*(r-n)<=q*(t+z) for t,z,n in zip(ts,ds,ns))
    return c,r,ds,ts,ns

if __name__=='__main__':
    good=auto=0;profiles=0
    for a in range(3,41):
        d=a-2
        for s in range(a,1201):
            P,tau,g,e,q,G,B=parameters(a,s)
            if tau and P>=d+ceildiv((a-1)*d*d,4):
                assert G;auto+=1
            if G:
                good+=1
                for b in (B,B+1,2*B+3,10**6+B):
                    verify(a,s,b);profiles+=1
    print('upper-tail accepted gap profiles',good,'checked formats',profiles,'large-P automatic',auto)
    for a,s in [(3,10),(4,8),(4,15),(5,15),(5,31),(6,21),(7,35),(8,48),(10,99),(20,500)]:
        P,tau,g,e,q,G,B=parameters(a,s)
        print('example',a,s,'P/tau',P,tau,'g/e',g,e,'q',q,'gate',G,'threshold',B,'format',verify(a,s,B)[:2] if G else None)
