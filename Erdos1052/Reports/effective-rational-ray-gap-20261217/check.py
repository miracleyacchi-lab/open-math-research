from fractions import Fraction as Q
from math import gcd, ceil

def gap(R):
    assert R > 1
    B0 = ceil(1 + 4/(R-1))
    best = 1+(R-1)/2
    nodes=0
    for x0 in range(2,B0+1):
        c=x0+1; alpha=Q(c)/R
        # C/M telescoping: F=c*M/x, U=c*M/(x-1)
        stack=[((x0,),1)]
        while stack:
            labels,M=stack.pop(); x=labels[-1]
            F=Q(c*M,x); U=Q(c*M,x-1)
            if F>=R: continue
            if U<R:
                best=max(best,U); continue
            nodes+=1
            t=x-alpha*M
            assert 0<t<=1
            best=max(best,F)
            k0=2//t+1
            assert k0*t-1>1
            # largest upper bound of all exits via k>=k0
            best=max(best,Q(c*M*k0,k0*x-2))
            for k in range(2,k0):
                y=k*x-1
                if all(gcd(y,z)==1 for z in labels):
                    stack.append((labels+(y,),M*k))
    assert best<R
    return R-best,nodes

# Independent BFS: uses product of factors directly and bounds all k>2b by monotonicity.
def independent(R):
    B0=ceil(1+4/(R-1)); best=1+(R-1)/2; nodes=0
    for x0 in range(2,B0+1):
        b=(Q(x0+1)/R).denominator
        queue=[((x0,),Q(x0+1,x0))]
        for labels,F in queue:
            x=labels[-1]
            if F>=R: continue
            U=F*Q(x,x-1)
            if U<R:
                best=max(best,U);continue
            nodes+=1;best=max(best,F)
            # include all exits (even noncoprime) to match conservative first check
            for k in range(2,2*b+2):
                y=k*x-1
                G=F*Q(y+1,y)
                if G>=R: continue
                V=G*Q(y,y-1)
                if V<R:
                    best=max(best,V);break # all higher k have smaller V
                if all(gcd(y,z)==1 for z in labels):
                    queue.append((labels+(y,),G))
            else: raise AssertionError('missing exit')
    assert best<R
    return R-best,nodes

if __name__=='__main__':
    for R in map(lambda p:Q(*p),[(2,1),(3,2),(4,3),(5,4),(6,5),(7,6),(9,8),(8,5),(10,7),(11,8),(13,10),(17,16)]):
        a=gap(R); b=independent(R); assert a==b,(R,a,b)
        print(f'R={R} delta={a[0]} viable_nodes={a[1]}')
