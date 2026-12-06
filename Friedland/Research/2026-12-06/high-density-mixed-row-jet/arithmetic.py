"""Integer-only checks and comparison with disjoint 1/2-slice menu."""
from math import gcd,lcm
from collections import Counter
from verify import routing,row_data

def ceildiv(a,b):return -(-a//b)

def C1(u,v,r,L):return max(0,max(0,u-L)*max(0,v-L)-(r-L))

def C2(u,v,r,L):
    D=u*v-r; S=u+v-2
    if L==0:return 2*D
    if L==1:return D+max(0,D-S)
    if L<=u:return max(0,2*D-L*S)
    a,b=max(0,2*u-L),max(0,v-L)
    return max(0,b-(r-L)) if a==1 else max(0,a*b-2*(r-L))

def old_bound(u,v,n,r):
    b=n//2
    def bal(R):
        q,t=divmod(R,b)
        return (b-t)*C2(u,v,r,q)+ (t*C2(u,v,r,q+1) if t else 0)
    return bal(r) if n%2==0 else min(C1(u,v,r,j)+bal(r-j) for j in range(min(u,r)+1))

def costs(u,v,n,r):
    S=u+v-2;D=u*v-r
    C={1:next((L for L in range(r+1) if C1(u,v,r,L)==0),r+1),
       2:next((L for L in range(r+1) if C2(u,v,r,L)==0),r+1)}
    for s in range(3,min(n,u//2)+1):
        L=max(2*s,ceildiv(s*D,S))
        if L<=min(u,r):C[s]=L
    dp=[0]+[r+1]*n
    for j in range(1,n+1):dp[j]=min(dp[j-s]+L for s,L in C.items() if s<=j)
    return dp[n]

def main():
    cnt=Counter()
    for s in range(3,8):
        for L in range(2*s,2*s+5):
            for u in (L,L+1,L+4):
                for v in (u,u+1,u+6,2*u):
                    D=L*(u+v-2)//s
                    routing(u,v,L,s,D);cnt['flow']+=1
    for u in range(5,17):
        for v in range(u,31):
            for n in range(v,min(50,(u-1)*(v-1))+1):
                S=u+v-2;r=ceildiv(u*v*n,n+S)
                if r//n<2:continue
                cnt['formats']+=1
                perms=[(u,v,n),(u,n,v),(v,n,u)]
                B=min(old_bound(a,b,c,r) for a,b,c in perms)
                g=lcm(gcd(r,u),gcd(r,v),gcd(r,n))
                c=min(costs(a,b,c,r) for a,b,c in perms)
                if B==0:cnt['old_raw']+=1
                if B<g:cnt['old_round']+=1
                if c<=r:cnt['new_raw']+=1
                if c<=r and B>=g:cnt['new_beyond_old_round']+=1
                if r*(n+S)==u*v*n and c<=r and B>=g:cnt['new_perfect_beyond_old_round']+=1
    for h in range(1000):
        j=12*h+5;u=8;v=3*j;n=6*j-6;r=16*(j-1);D=u*v-r;S=u+v-2
        assert r*(n+S)==u*v*n and v<=n<=(u-1)*(v-1) and r//n>=2
        assert 3*D==8*S and n%3==0 and r==8*(n//3)
        assert old_bound(u,v,n,r)==2*(j-1)*(j+2)
        assert lcm(gcd(r,u),gcd(r,v),gcd(r,n))==2*(j-1)
        cnt['family']+=1
    # The family comparison above is for this fixed split axis; the scan uses all three axes.
    print(dict(cnt))
    for u,v,n in [(7,7,9),(7,10,15),(8,15,24)]:
        r=ceildiv(u*v*n,u+v+n-2);g=lcm(gcd(r,u),gcd(r,v),gcd(r,n))
        perms=[(u,v,n),(u,n,v),(v,n,u)]
        print('example',u,v,n,r,'old fixed',old_bound(u,v,n,r),'old all',min(old_bound(a,b,c,r) for a,b,c in perms),'divisor',g,'new all minimum labels',min(costs(a,b,c,r) for a,b,c in perms))
    print('PASS')
if __name__=='__main__':main()
