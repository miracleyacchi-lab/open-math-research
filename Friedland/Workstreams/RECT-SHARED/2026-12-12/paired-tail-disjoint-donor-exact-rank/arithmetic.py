# Exact arithmetic subset of executed verify.py
def profile(b,c):
    r=(3*b*c+b+c)//(b+c+1)
    return 2*b-r,r-b,r-c,c-b,2*c-r,r*(b+c+1)-3*b*c
def h2_defect(n,m,k,l):
    q,u=divmod(m,n);K=k+2;D=l-1
    return (n-u)*max(0,D-q*K)+u*max(0,D-(q+1)*K)
def pure_bound(n,m,k,l,v):
    q,u=divmod(m-v,n);K=k+2;D=l-1
    return (n-u)*min(D,q*K)+u*min(D,(q+1)*K)+v*K
num=passpure=maxv=maxd=0
for b in range(5,401):
    for c in range(b+1,2*b-2):
        n,m,k,s,l,sg=profile(b,c);K=k+2;D=l-1;q,u=divmod(m,n)
        assert m*K-n*D==sg>=0
        d=max(0,D-q*K)
        defect=h2_defect(n,m,k,l);assert defect==(n-u)*d
        if d:
            assert 0<d<K
            v=((n-u)*d+K-d-1)//(K-d)
            assert 1<=v<=u
            assert pure_bound(n,m,k,l,v-1)<n*D<=pure_bound(n,m,k,l,v)
            maxv=max(maxv,v);maxd=max(maxd,defect)
        else:passpure+=1
        if n>1:
            vD=((l-k)*(n-1)+(m-n+3)-1)//(m-n+3)
            assert 1<=vD<=k
        num+=1
print('arithmetic',num,'one-hot sufficient',passpure,'one-hot obstructed',num-passpure,'max necessary mixed B rows',maxv,'max one-hot defect',maxd)
