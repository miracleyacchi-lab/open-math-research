def fmt(A,B,C):
    L=A+B-2;s=A//2;r=(A*B*C+L+C-1)//(L+C);m,q=divmod(r,s)
    return L,s,r,m,q,2*B*C-m*(L+C),m-B,2*B-m,C-m


def negative(A,B,C):
    L,s,r,*_=fmt(A,B,C)
    a,b=sorted((A,B));E=a*b-r
    t=max(i for i in range(1,a+1) if i*(L-i+1)<=E)
    return E>t*L,t


def clipgate(A,B,C):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    if not(A%2==0 and A>=6 and B>=4 and L<C<(A-1)*(B-1) and 1<=q<s):return False
    assert D>=0 and k>=3 and m+1<C
    if r-C<(k-1)//2:return False
    z=min(q,s-q)
    counts=[j for _ in range(z) for j in (m,m+1)]+[m+int(2*q>s)]*(s-2*z)
    assert len(counts)==s and sum(counts)==r
    for i,Mi in enumerate(counts):
        Mj=counts[i-1]
        K=2*B-Mi;l=C-Mi;d=min(Mj-B+2,K)
        if Mj*d+2*(r-Mi-Mj)<K*l:return False
    return True

from itertools import combinations
from collections import Counter
def words(s,q):
    seen=set()
    z=min(q,s-q)
    for x in [[j for _ in range(z) for j in (0,1)]+[int(2*q>s)]*(s-2*z),[0]*(s-q)+[1]*q,[(i+1)*q//s-i*q//s for i in range(s)]]:
        x=tuple(x)
        if x not in seen:
            seen.add(x);yield x
def gate(A,B,C,x,w):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    M=[m+i for i in x];K=[2*B-v for v in M];D=[v-B for v in M]
    rem=[D[h]-sum(K[(h+j)%s]-2 for j in range(1,w+1)) for h in range(s)]
    if min(rem)<0:return False
    for g in range(s):
        l=C-M[g]-sum(M[(g-j)%s] for j in range(1,w+1))
        if l<=0:continue
        if w==s-1:return False
        h=(g-w-1)%s
        N=r-C+l-M[h]
        if min(rem[h]+2,K[g])*M[h]+2*N<K[g]*l:return False
        if N and r-C<(K[g]-1)//2 and min(rem[h]+2,K[g])*M[h]<K[g]*l:return False
    return True
def find(A,B,C):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    if not 1<=q<s:return
    for x in words(s,q):
        for w in range(s-1,-1,-1):
            if gate(A,B,C,x,w):return x,w
if __name__=='__main__':
    co=Counter();best={};examples=[]
    for A in range(6,33,2):
        for B in range(4,71):
            L=A+B-2
            for C in range(L+1,min((A-1)*(B-1),300)):
                L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
                if not q:continue
                sol=find(A,B,C)
                if not sol:continue
                x,w=sol;co['all']+=1
                if w:co['w>0']+=1
                if not clipgate(A,B,C):
                    co['outside C']+=1
                    neg,t=negative(A,B,C)
                    if neg:co['outside C negative']+=1
                    if w and neg and de>2:
                        key=(A>B and B%2==1,w)
                        if key not in best or A*B*C<best[key][0]:
                            best[key]=(A*B*C,(A,B,C),r,de,w,q,x)
    print(co,best)
