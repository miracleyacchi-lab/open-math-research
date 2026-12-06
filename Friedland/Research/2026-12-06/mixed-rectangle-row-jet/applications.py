"""Exact arithmetic comparisons for perfect q=1 formats and a symbolic family."""
from math import gcd

def previous(m,k,u,v):
    l=m+k;A=u+v-2*l;S0=2*l-2
    return any(k*(S0+z)//m+k*(A-z)//m==k*(S0+A)//m for z in range(v-l+1))

if __name__=='__main__':
    total=0;gaps=[]
    for u in range(4,151):
        for v in range(u,151):
            S=u+v-2
            for d in range(2,S):
                g=gcd(S,d);m=S//g;k=d//g;l=m+k;r=u*v-S-d
                if not (m>k and l<=u and r%l==0):continue
                B=r//l;n=m*B;t=k*B
                if not (v<=n<=(u-1)*(v-1) and 0<t<n):continue
                total+=1
                assert r*(n+S)==u*v*n
                if k>=2 and not previous(m,k,u,v):gaps.append((u,v,n,r,t,d,m,k,l,B))
    print('perfect primitive anchor-feasible:',total,'previous carry gaps with k>=2:',len(gaps))
    print('first 5:',gaps[:5])
    for a in range(3,1000,2):
        l=a*(a+4);m=l-2;k=2;u=l+a;v=2*l-4-a;B=2*l+a-8
        n=m*B;t=k*B;r=l*B;S=u+v-2;d=6
        assert u<=v<=n<=(u-1)*(v-1) and 0<t<n and r==u*v-S-d
        assert S==3*m and n*d==t*S and r*(n+S)==u*v*n
        assert l<=u<2*l and gcd(m,k)==1 and d*((n+t-1)//t)>S
        # Since A=m-2 and m is odd, previous equality requires z=A.
        A=u+v-2*l;assert u-l>0 and v-l<A
        if a<100:assert not previous(m,k,u,v)
    print('infinite-family arithmetic for odd a=3..999: 499 cases PASS')
    for a in (3,5,7):
        l=a*(a+4);m=l-2;B=2*l+a-8
        print('family',a,'format',(l+a,2*l-4-a,m*B),'rank',l*B,'ratio',(m,2),'components',B)
