from math import prod, isqrt
import json
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def val(n,p):
    k=0
    while n%p==0: n//=p; k+=1
    return k
def packet(x,q,j):
    return (x**(q**j)+1)//(x**(q**(j-1))+1)
def check():
    counts=dict(profiles=0,divisibility=0,primitive=0,exceptional=0,known_upn=0,source_obstructions=0)
    ps=[r for r in range(2,1000) if prime(r)]
    for x in range(2,41):
        for q in (5,11,17,23):
            for j in (1,2):
                Q=packet(x,q,j)
                assert Q%2==1 and Q%3==(2 if x%3==2 else 1)
                assert val(Q,q)==int((x+1)%q==0)
                demand=(x%3==2)!=((x+1)%q==0)
                assert (Q//q**val(Q,q))%3==(2 if demand else 1)
                counts['profiles']+=1
                for r in ps:
                    counts['divisibility']+=1
                    if Q%r: continue
                    if r==q:
                        assert (x+1)%q==0 and Q%(q*q)!=0
                        counts['exceptional']+=1
                    else:
                        assert r%(2*q**j)==1 and pow(x,q**j,r)==r-1 and pow(x,q**(j-1),r)!=r-1
                        counts['primitive']+=1
    known=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]
    for f in known:
        assert prod(p**k+1 for p,k in f.items())==2*prod(p**k for p,k in f.items())
        H={p for p,k in f.items() if p==2 or k>=2}; R={p for p in H if p>2 and p%3==2}
        B=f.get(3,0)-sum(val(p**f[p]+1,3) for p in H)
        assert B>=0 and B==sum(val(p+1,3) for p in f.keys()-H)
        for p in H:
            N=f[p]; b=N&-N; m=N//b; x=p**b
            layers=[(q,j) for q in range(5,m+1) if prime(q) and q%3==2 and (x%3==2)!=((x+1)%q==0) for j in range(1,val(m,q)+1)]
            assert len(layers)<=B+len(R-{p})
            if B==0:
                assert prod((r-1)//2 for r in R-{p})%prod(q**j for q,j in layers)==0
        counts['known_upn']+=1
    for q,root,child in [(13,2731,683),(19,174763,43691),(31,715827883,59),(43,2932031007403,83)]:
        assert prime(q) and prime(root) and prime(child)
        assert (2**q+1)%root==0 and (root+1)%child==0 and child%3==2 and child!=5
        counts['source_obstructions']+=1
    r,s=1777,25781083
    assert prime(r) and prime(s) and (2**37+1)%(r*s)==0 and (r+1)%7==(s+1)%7==0
    counts['source_obstructions']+=1
    assert packet(4,5,1)==205==5*41 and prime(41) and (41+1)%3==0
    return counts
if __name__=='__main__': print(json.dumps(check(),sort_keys=True))
