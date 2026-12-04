def check(a,d,s):
    b=2*d;c=a+b-2+s;D=d*s;den=a+b+c-2;Q=(a*D+den-1)//den;e=D-Q
    B0=min(d*(c-1-a),c-1);m=(a+Q-1)//Q;h=(a//2+Q-1)//Q
    valid=(D<=c-2*d and d<=Q<D and Q<=a//2 and c<(b-1)*(a-1))
    new=valid and e*h+Q<=B0+d and e*m+Q<=B0+2*d-1
    old=e*m+Q<=min(d*(c-a),c)
    r=a*d+Q;delta=r*den-a*b*c
    assert 0<=delta<den
    return new,old,delta

if __name__=='__main__':
    for k in range(2,10002):
        d=2*k;Q=3*k-1;a=d*Q;b=2*d;c=a+2*d+1
        new,old,delta=check(a,d,3)
        assert new and not old and delta==12*k*k-7*k+1
        assert a+b+c-2-delta==11*k-2
        assert (3*k+1)*d+Q-c==3*k-2
        assert (c-1+2*d-1)-((3*k+1)*d+Q)==k
    print('PASS family 10000 cases k=2..10001')
    count=perfect=eligible=0
    for d in range(2,61):
        for n in range(d,1001):
            for s in range(2,41):
                new,old,delta=check(2*n,d,s)
                if new:
                    eligible+=1
                    if not old:count+=1;perfect+=delta==0
    assert (eligible,count,perfect)==(1031,526,0)
    print('PASS scan',eligible,count,perfect)
