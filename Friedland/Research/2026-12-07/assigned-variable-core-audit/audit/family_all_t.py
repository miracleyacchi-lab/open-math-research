"""Exact arbitrary-t quota construction; the infinite proof is separate."""
from variable_core import parameters, quota_cap, plans

def classes(t):
    assert t>=4
    s=4*t*t;m=(2*t-1)*(6*t-5);h=3*t*t-t+1
    P=parameters(s,m,h);H=h-1
    assert P.r==t*t*(6*t-5)**2 and P.r*(m+s-1)==s*m*m
    assert (P.k,P.W,P.e,P.A,P.L)==(9*t*t,9*t*t-15*t+4,t*t+t-2,27*t*t-36*t+9,t*t-t+1)
    assert P.k>=s and P.k>P.h and H%2==0
    q3=1 if P.W%4==2 else 2;q2=(P.W-6*q3)//4
    assert q2>=t*t and q2*4+q3*6==P.W
    assert P.Q>=6*H+1 and P.L>=13
    group=[]
    for z,n in [(2,3*t*t),(3,t*t)]:
        if t%2:group.append((n,z,0))
        else:
            assert n%2==0
            group.extend([(n//2,z,1),(n//2,z,-1)])
    assert sum(n for n,z,sign in group)==s
    assert sum(n*z for n,z,sign in group)==P.k
    assert sum(n*sign for n,z,sign in group)==0
    for j in (0,1):
        target=q3*P.k;low_sum=0;high_sum=0;Dsum=0
        for n,z,sign in group:
            R=z*H+sign*(1 if j==0 else -1)
            assert R<=z*(2*h-z-1) and R<=P.Q
            assert (P.A-R)%2==0
            D=(P.A-R)//2;low=2*q3-(D%2);high=low+2
            assert D>=82 and 3*high<=D and high<=q3*P.L
            assert D<=2*q2*P.L
            low_sum+=n*low;high_sum+=n*high;Dsum+=n*D
        assert Dsum==P.k*P.W//2
        assert low_sum<=target<=high_sum and (target-low_sum)%2==0
        assert (Dsum-3*target)//2==q2*P.k
    return P,q2,q3,group

def explicit(t,pack_blocks=False):
    P,q2,q3,group=classes(t);Z=[];signs=[]
    for n,z,sign in group:Z.extend([z]*n);signs.extend([sign]*n)
    X=[];Y=[]
    for j in (0,1):
        D=[(P.A-z*(P.h-1)-sign*(1 if j==0 else -1))//2 for z,sign in zip(Z,signs)]
        y=[2*q3-v%2 for v in D]
        add=(q3*P.k-sum(y))//2
        assert 0<=add<=P.s
        for i in range(add):y[i]+=2
        x=[(v-3*w)//2 for v,w in zip(D,y)]
        assert sum(x)==q2*P.k and sum(y)==q3*P.k
        X.append(x);Y.append(y)
    cap,R=quota_cap(P,q2,q3,Z,X,Y)
    assert cap==0
    assert all(sum(v)==2*z*(P.h-1) for z,v in zip(Z,R))
    if pack_blocks:plans(P,q2,q3,X,Y)
    return P,q2,q3,Z,X,Y

if __name__=='__main__':
    for t in range(4,10004):classes(t)
    for t in range(4,41):explicit(t)
    for t in range(4,9):explicit(t,True)
    print('ALL_T_COMPRESSED_ARITHMETIC_PASS 10000 t=4..10003')
    print('ALL_T_EXPLICIT_QUOTAS_PASS 37 t=4..40')
    print('ALL_T_LITERAL_TOKEN_PACKINGS_PASS 5 t=4..8')
    for t in (4,5,6,10,15,25,100):
        P,q2,q3,group=classes(t)
        print('FAMILY',t,'a,m,r',2*P.s,P.m,P.r,'h,k',P.h,P.k,'q2,q3',q2,q3,'cap',0)
