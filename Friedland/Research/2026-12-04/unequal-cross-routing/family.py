from math import isqrt
n=0
for m in range(4,1004):
    for b in sorted({4*m+2, 2*m*(m-1)-2, 2*((4*m+2+2*m*(m-1)-2)//4)}):
        a=4*m+2;c=3*b-4*m;h=a+b-2;r=(2*m+1)*c//2
        d=(a-m)*(b-m)-(r-m);e=(a-m-1)*(b-m-1)-(r-m-1)
        assert b%2==0 and a<=b<=c<=(a-1)*(b-1) and c%2==0
        assert 4*m+2<=b<2*m*(m-1) and c<=r<=a*b-h
        assert r*(h+c)==a*b*c and r//c==m and r%c==c//2
        assert d==m*(m-1)+h//2 and e==m*(m+1)-h//2>0 and d+e==2*m*m
        assert a-2*m-1>=m+1 and b-2*m-1>=2*m+1
        n+=1
print('family checks',n)
