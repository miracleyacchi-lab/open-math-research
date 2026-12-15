import random
from collections import Counter
P=1009

def rank(M,n=None):
    M=[list(row) for row in M]; n=n if n is not None else (len(M[0]) if M else 0)
    r=0
    for j in range(n):
        i=next((i for i in range(r,len(M)) if M[i][j]%P),None)
        if i is None:continue
        M[r],M[i]=M[i],M[r];v=pow(M[r][j]%P,-1,P)
        M[r]=[x*v%P for x in M[r]]
        for i in range(r+1,len(M)):
            v=M[i][j]%P
            if v:M[i]=[(x-v*y)%P for x,y in zip(M[i],M[r])]
        r+=1
    return r

def trans(M):return list(map(list,zip(*M)))
def prod(A,B):return [[sum(x*y for x,y in zip(row,col))%P for col in zip(*B)] for row in A]
def null(M,n):
    M=[list(row) for row in M];piv=[];r=0
    for j in range(n):
        i=next((i for i in range(r,len(M)) if M[i][j]%P),None)
        if i is None:continue
        M[r],M[i]=M[i],M[r];v=pow(M[r][j]%P,-1,P);M[r]=[x*v%P for x in M[r]]
        for i in range(len(M)):
            if i==r:continue
            v=M[i][j]%P
            if v:M[i]=[(x-v*y)%P for x,y in zip(M[i],M[r])]
        piv.append(j);r+=1
    out=[]
    for j in range(n):
        if j in piv:continue
        x=[0]*n;x[j]=1
        for i,k in enumerate(piv):x[k]=-M[i][j]%P
        out.append(x)
    return out

def regress():
    rng=random.Random(20261215);n=0
    for ax in range(2,8):
        for by in range(ax,10):
            for k in range(1,ax+1):
                L=ax+by
                H=[[0]*L for _ in range(L)]
                for i in range(k):H[i][ax+i]=H[ax+i][i]=1
                for z in (1,3,6,10):
                    for mode in range(3):
                        J=[[rng.randrange(P) if mode==0 or (mode==1 and (i<k or ax<=i<ax+k)) or (mode==2 and not(i<k or ax<=i<ax+k)) else 0 for _ in range(z)] for i in range(L)]
                        jt=trans(J);ell=rank(J);rho=rank([J[i] for i in list(range(k,ax))+list(range(ax+k,L))],z)
                        W=null(jt,L);Hrest=prod(prod(W,H),trans(W)) if W else []
                        s=rank(Hrest);full=[H[i]+J[i] for i in range(L)]+[row+[0]*z for row in jt]
                        assert rank(full)==2*ell+s
                        R=null(full,L+z);e=rank([x[:L] for x in R],L)
                        assert e==L-ell-s
                        assert s>=max(0,2*k-2*ell+2*rho)
                        assert e<=L-max(ell,2*k-ell+2*rho)
                        assert e+k+rho<=L
                        n+=1
    print('exact block-Hessian regressions:',n)

def ceil(x,y):return -(-x//y)
def arith(a,b,c):
    L=a+b-2;r=ceil(a*b*c,L+c);E=a*b-r;h=r-c;d=E-L;S=r*L-c*E;e0=ceil(S+1,h)
    return L,r,E,h,d,S,e0

def family():
    n=0
    for a in range(4,10001):
        b=a+1;c=(a-1)**2
        L,r,E,h,d,S,e0=arith(a,b,c)
        assert (L,r,E,h,d,S,e0)==(2*a-1,a*(a-1),2*a,a-1,1,a*(a-1),a+1)
        assert (a-2)*(L-(a-2))<r and e0>L-(a-1)
        n+=1
    print('family arithmetic regressions (proof is symbolic):',n)

def compare(a,b,c):
    L,r,E,h,d,S,e0=arith(a,b,c)
    ds=[max(0,(a-j)*(b-j)-(r-j)) for j in range(1,a+1)]
    old=new=0;cuts=Counter()
    for p in range(1,min(c,E)+1):
        low=max(1,max(ceil(p-dj,j) for j,dj in enumerate(ds,1)))
        hi=min(p-1,L-e0)
        if low>hi:continue
        for k in range(1,a):
            if k*(L-k)<r:continue
            A,B=a-k,b-k
            for t in range(min(p-1,A*B-1)+1):
                old+=1
                rho=max(0,t-(A-1)*(B-1))
                lo=max(low,rho,e0+2*k+2*rho-L)
                if lo<=hi:new+=1
                else:cuts['normal-rho' if rho else 'rank-k']+=1
    return old,new,dict(cuts)

if __name__=='__main__':
    regress();family()
    for abc in [(4,5,9),(5,6,7),(8,8,9),(10,10,11),(10,10,40),(10,10,75),(10,20,21),(10,20,60),(10,50,75),(20,20,300),(20,30,31),(30,30,200)]:print(abc,compare(*abc))
