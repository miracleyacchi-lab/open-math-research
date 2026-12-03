"""Further regressions for arbitrary marked counts and general M family."""
import numpy as np
from verify_F048 import null,rank,ev,rows

def arithmetic(M,t):
    a=(4*M+2)*t;b=(4*M+2)*(2*M*t-1);s=a+b-2;L=4*t-1;c=s*L;r=(M*s-1)*L
    assert a*b==(M*s-1)*(L+1) and r*(s+c)==a*b*c
    assert 3<=a<=b<=c<=(a-1)*(b-1) and r%2==1 and all(v%2==0 for v in (a,b,c))
    assert r>=a+b and (a-(M-1))//M*((b-M)//M)>=s//2+1
    assert (a-M)//M*((b-M-1)//M)>=2
    # Check exact pure + mixed budget without constructing exponentially large matrices.
    S=(M-1)*(M-2)//2;U=M*(M-1)//2;T=(s-1)*L
    assert T>=c//2 and T-c//2==L*(s//2-1)
    assert a*b-r-(M-1)*s+2*S==2*(S-1+s//2)+1
    assert a*b-r-M*s+2*U==2*(U-1)+1
    assert 2*(L*S+T*U)==L*(2*S+s-1)+T*(2*U-1)
    assert c>s+4
    return a,b,c,r

def arbitrary_pair(m,p):
    a=b=2*m+3;s=a+b-2;r=a*b-m*s+m*(m-1)-3
    # Two targets of size m. Pure source labels are pairs; mixed source m+1.
    G=[list(range(m)),list(range(m,2*m)),[2*m,2*m+1],[2*m+2,2*m+3],list(range(2*m+4,3*m+5))]
    G += [[i] for i in range(3*m+5,r)]
    i,j=G[4][-2:];t=G[5][0]
    pure=[[(G[2][0],G[2][1]),(G[2][1],G[2][0])],[(G[3][0],G[3][1]),(G[3][1],G[3][0])]]
    assert a-m==(m+1)+2 and b-m-1>=m+1
    rng=np.random.default_rng(48200+10*m+p)
    for attempt in range(5):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64);S=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p
        B=null(np.delete(S,t,axis=0),p);R=np.array([ev(X[i],Y[j]),ev(X[j],Y[i])]);N=[]
        for h in range(2):
            W=B@null(rows(X,Y,G,pure,h)@B%p,p)%p
            if W.shape[1]!=2 or rank(R@W%p,p)!=2:break
            N.append(W)
        if len(N)<2:continue
        Q=np.vstack([np.hstack([R@W%p for W in N]),np.r_[S[t]@N[0]%p,np.zeros(2,np.int64)],np.r_[np.zeros(2,np.int64),S[t]@N[1]%p]])
        if rank(Q,p)==4:break
    else:raise AssertionError((m,p))
    print(f'ARBITRARY_PAIR m={m} mixed_source={m+1} a=b={a} r={r} p={p} rank=4/4 attempt={attempt+1}',flush=True)
if __name__=='__main__':
    count=0
    for M in range(3,101):
        for t in range(M,M+100):arithmetic(M,t);count+=1
    print(f'{count} general two-parameter family arithmetic checks',flush=True)
    for p in (1009,1013):
        for m in range(2,9):arbitrary_pair(m,p)
    print('ALL_GENERAL_CHECKS_PASSED',flush=True)
