from math import gcd
from verify import rank, pencil_delta, jac
import numpy as np

def criterion(a,b,c,r,w):
    dims=[a,b,c]; dims.remove(w); x,y=sorted(dims)
    if w%2 or (2*r)%w:return False
    p=2*r//w
    return 2<=p<=x

def global_certificate(a,b,c,P):
    assert a%2==0
    r=a*b//2; assert c==a+b-2
    for seed in range(8):
        rng=np.random.default_rng(seed)
        y=rng.integers(P,size=(r,b)); z=rng.integers(P,size=(r,c))
        x=np.zeros((r,a),dtype=np.int64)
        for g in range(a//2):x[g*b:(g+1)*b,2*g:2*g+2]=rng.integers(P,size=(b,2))
        # local blocks share the same y,z across every block
        blocks=[]
        for g in range(a//2):
            ids=set(range(g*b,(g+1)*b))
            M=[(y[i],z[i],x[i,2*g:2*g+2]) for i in ids]
            N=[(y[i],z[i]) for i in range(r) if i not in ids]
            blocks.append(rank(jac(b,c,2,M,N,P),P))
        if all(k==2*b*c for k in blocks):
            J=jac(a,b,c,list(zip(x,y,z)),[],P)
            assert rank(J,P)==a*b*c
            print('common-factor full original',P,(a,b,c),'r',r,'rank',a*b*c,'block ranks',blocks,'seed',seed,flush=True)
            return
    raise RuntimeError((a,b,c,P,blocks))

def main():
    for P in (1009,1013):
        for a,b in [(4,5),(6,5),(6,7),(8,5),(6,9)]:global_certificate(a,b,a+b-2,P)
    total=good=coprime=0; missed=[]; allaxis=0
    for a in range(3,21):
        for b in range(a,51):
            s=a+b-2
            for c in range(b,(a-1)*(b-1)+1):
                num=a*b*c; denom=s+c
                if num%denom:continue
                r=num//denom
                if a==3 and b==c and b%2:continue
                total+=1;assert r>=c
                flags=[]
                for w in (a,b,c):
                    if w%2:continue
                    dims=[a,b,c];dims.remove(w);x,y=sorted(dims);k=w//2
                    # every block has all r labels, p marked and r-p dummy.
                    # The exact minimum is found by a binary search; monotonicity
                    # also follows by adding a mark in place of a dummy.
                    lo,hi=0,r
                    while lo<hi:
                        m=(lo+hi)//2
                        if pencil_delta(x,y,m,r-m)==0:hi=m
                        else:lo=m+1
                    via_formula=pencil_delta(x,y,lo,r-lo)==0 and k*lo<=r
                    via_criterion=criterion(a,b,c,r,w)
                    assert via_formula==via_criterion,(a,b,c,r,w,lo)
                    allaxis+=1;flags.append(via_criterion)
                ok=any(flags);good+=ok
                if not ok and len(missed)<8:missed.append((a,b,c,r))
                if gcd(r,c)==1:
                    coprime+=1;assert c==s and ok
    print('perfect scan a=3..20 b=a..50, critical c: total',total,'two-block-width-2 covered',good,'coprime',coprime,'axes audited',allaxis)
    print('uncovered examples',missed)
    print('ALL_GLOBAL_CHECKS_PASSED')
if __name__=='__main__':main()
