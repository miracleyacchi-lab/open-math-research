"""Exact pure largest-axis 2/3/4 support gate within known local theorem regimes."""
from collections import Counter
def params(a,b,c):
    r=(a*b*c+a+b+c-3)//(a+b+c-2);L=a+b-2;H=a*b-r
    return r,L,H
def valid(e,a,L,H):
    t=(e*H+L-1)//L
    if e==2:return 2<=t<=a
    if e==3:return 3<=t and 2*t<=3*a-2
    if e==4:return 4<=t<=2*a-4
    raise ValueError(e)
def min_cost(a,b,c,choices=(2,3,4)):
    r,L,H=params(a,b,c);cost={e:(e*H+L-1)//L for e in choices if valid(e,a,L,H)}
    dp=[0]+[10**12]*c
    for t in range(1,c+1):dp[t]=min((dp[t-e]+w for e,w in cost.items() if e<=t),default=10**12)
    return dp[c],r,cost
def defect_for_partition(a,b,c,part):
    r,L,H=params(a,b,c);assert sum(part)==c
    rs=[];n0=0
    for e in part:
        x,z=divmod(e*H,L);n0+=x;rs.append(z);assert x>=e and valid(e,a,L,H)
    K=r-n0;assert K>=0
    return sum(sorted(rs,reverse=True)[K:]),K
if __name__=='__main__':
    C=Counter()
    for a in range(5,25):
        for b in range(a,41):
            for c in range(b+1,min((a-1)*(b-1),3*b+1)):
                cost23,r,_=min_cost(a,b,c,(2,3));cost234,_,_=min_cost(a,b,c)
                good23=cost23<=r;good234=cost234<=r
                C['total']+=1;C['23']+=good23;C['234']+=good234;C['added']+=good234 and not good23
                C['perfect_added']+=good234 and not good23 and r*(a+b+c-2)==a*b*c
    print(dict(C))
    for m in range(1,1001):
        a,b,c,r=5,4*m+1,12*m,15*m
        assert min_cost(a,b,c)[0]==r and params(a,b,c)[0]==r and a*b*c==r*(a+b+c-2)
        assert 5<=a<=b<c<(a-1)*(b-1) and defect_for_partition(a,b,c,[4]*(c//4))[0]==0
    print('family 1000 passed')
