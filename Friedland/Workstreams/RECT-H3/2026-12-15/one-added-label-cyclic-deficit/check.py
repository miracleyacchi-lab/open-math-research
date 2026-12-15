from collections import Counter
def audit(s,b,k,delta):
    a=2*s;m=2*b-k;L=a+b-2
    assert (m*L+delta)%k==0
    c=(m*L+delta)//k
    assert a<=b<L<c<(a-1)*(b-1)
    R=(a*b*c+L+c-1)//(L+c)
    D=m-b;H=s*k-L;v=s*m-c
    assert delta==2*b*c-m*(L+c) and R==s*m+1
    assert b<m<c and k>=4 and m-k>=2 and v>=H>=1
    w,d=divmod(D,k-2)
    assert w<=s-2
    ep=c-(w+1)*m;N=(s-w-2)*m
    assert k*ep-m*(d+2)==2*N+delta>0
    if w<=s-3:assert v>=k-1
    else:
        assert d==k-2-H
        j=(H+3)//2
        assert j-1<=v and j<=k and 2*j>=k-d and m-j+1>=ep
    E=a*b-R
    t=max(i for i in range(1,a+1) if i*(L-i+1)<=E)
    return c,w==s-2,E>t*L
if __name__=='__main__':
    counts=Counter()
    for s in range(3,27):
        a=2*s
        for b in range(a,501):
            L=a+b-2
            for k in range(4,b):
                for de in (1,2):
                    m=2*b-k
                    if (m*L+de)%k:continue
                    c=(m*L+de)//k
                    if not L<c<(a-1)*(b-1):continue
                    c,last,neg=audit(s,b,k,de)
                    counts[de,last,neg]+=1
    print('enumerated shapes',sum(counts.values()),sorted(counts.items()))
    for s in (3,4,5,12,25,100,1000,10000):
        for n in (s,s+1,2*s,100*s,10000*s):
            for de in (1,2):
                k=2*n*(n+2*s-2)+de;b=k+n
                c,last,neg=audit(s,b,k,de)
                assert neg
    print('80 exact unbounded-family formula regressions (not proof)')
    for a,b,c in [(6,7,15),(6,7,20),(6,7,28),(6,9,34),(6,69,330),(6,72,345)]:
        s=a//2;L=a+b-2
        m=2*b*c//(L+c);de=2*b*c-m*(L+c);k=2*b-m
        print((a,b,c),'R',s*m+1,'delta',de,'last,negative',audit(s,b,k,de)[1:])
    print('PASS')
