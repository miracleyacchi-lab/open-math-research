import sys
sys.path.insert(0,'../h3_g39');sys.path.insert(0,'../multi-donor-chunks-and-full-windows')
from explore import *

def gate_noline(A,B,C,x,w):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C);M=[m+i for i in x];K=[2*B-v for v in M];D=[v-B for v in M];rem=[D[h]-sum(K[(h+j)%s]-2 for j in range(1,w+1)) for h in range(s)]
    if min(rem)<0:return False
    new=False
    for g in range(s):
        l=C-M[g]-sum(M[(g-j)%s] for j in range(1,w+1))
        if l<=0:continue
        if w==s-1:return False
        h=(g-w-1)%s;N=r-C+l-M[h];P=M[h]*min(rem[h]+2,K[g])
        if P+2*N<K[g]*l:return False
        if P<K[g]*l and r-C<(K[g]-1)//2:new=True
    return new
if __name__=='__main__':
    co=Counter();examples=[]
    for A in range(6,41,2):
        for B in range(5,401):
            # need r-C small compared with k; only upper tail relevant
            U=(A-1)*(B-1)
            for C in range(max(A+B-1,U-(2*B//(A//2)+8)),U):
                L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
                if not q or r-C>=(k-1)//2:continue
                sol=next(((x,w) for x in words(s,q) for w in range(s) if gate_noline(A,B,C,x,w)),None)
                if sol:
                    co['passes removed line gate']+=1
                    if not find(A,B,C):
                        co['outside comparison']+=1
                        if len(examples)<10:examples.append((A,B,C,r,k,sol))
    print(co,examples)
