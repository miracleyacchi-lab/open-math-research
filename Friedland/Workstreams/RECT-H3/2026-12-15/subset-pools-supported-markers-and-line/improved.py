import sys
sys.path.insert(0,'../h3_g39');sys.path.insert(0,'../multi-donor-chunks-and-full-windows')
from packing import *
from itertools import combinations

def pool_ok(H,F,K,B,g,rem):
    active={h for h in H if rem[h]}
    if len(active)<=1:return True
    if any(F[h]&active for h in active):return False
    cnt=Counter(f for h in active for f in F[h]);shared={f for f,v in cnt.items() if v>1}
    return all(B>=2*(K[g]+sum(K[f] for f in F[h] & shared)) for h in active)

def gates(R,M,K,C,g,F,p,d,level=2,detail=False):
    fs=[h for h in range(len(M)) if g in F[h]];ps=[h for h in range(len(M)) if p[h]==g];l=C-M[g]-sum(M[h] for h in fs);N0=R-M[g]-sum(M[h] for h in fs+ps)
    if l<=0:return (0,None) if detail else 0
    k=K[g];B=(M[g]+k)//2
    eff={h:min(d[h]+2,k) for h in ps};caps={h:M[h]*eff[h] for h in ps};floors={h:a//k for h,a in caps.items()};rem={h:a%k for h,a in caps.items()}
    def calc(H):
        chunk=[h for h in ps if h not in H];lr=max(0,l-sum(floors[h] for h in chunk))
        if lr==0:return 0,(tuple(H),0,N0,0,tuple((h,floors[h],M[h]) for h in chunk))
        use={h: (k*floors[h]+eff[h]-1)//eff[h] if level else M[h] for h in chunk}
        N=N0+sum(M[h]-use[h] for h in chunk);P=sum(caps[h] for h in H)
        ret=max(0,k*lr-P-2*N)
        if P<k*lr and H and sum(M[h] for h in H)+N-lr<(k-1)//2:ret+=k*lr
        return ret,(tuple(H),lr,N,P,tuple((h,floors[h],use[h]) for h in chunk))
    opts=[()]+[(h,) for h in ps]
    if level==2 and B>=2*k:
        for z in range(2,len(ps)+1):
            for H in combinations(ps,z):
                if pool_ok(H,F,K,B,g,rem):opts.append(H)
    best=min((calc(H) for H in opts),key=lambda t:t[0]);return best if detail else best[0]

def details(A,B,C,M,F,p,d):
    L,s,R,m,q,de,D,k,ell=fmt(A,B,C);K=[2*B-v for v in M];F=[set(z) for z in F]
    return [[gates(R,M,K,C,g,F,p,d,lev,True) for g in range(s)] for lev in range(3)]

if __name__=='__main__':
    A,B,C=18,8,79;M=[12]*6+[13]*3;F=[[3],[2,5],[1,4],[0,5],[0,6,8],[2],[3,5,7],[2,4],[0,3]];p=[1,6,None,None,7,4,1,1,1];d=[2,0,0,0,0,2,0,1,1]
    for lev,ds in enumerate(details(A,B,C,M,F,p,d)):print(lev,ds)
