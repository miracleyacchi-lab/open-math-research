"""Integer audit, not a substitute for the algebraic proof."""
from math import gcd
count=even=odd=0;examples=[]
for a in range(4,101):
    for b in range(a,1001):
        s=a+b-2;r=(a-2)*(b-2)+1;D=2*s-1
        if r%D:continue
        l=r//D;c=l*s
        if not (b<=c<=(a-1)*(b-1)):continue
        assert a>=5 and r*(s+c)==a*b*c and a*b-r==D
        assert r==2*c-l and (a-1)*(b-1)-(r-1)==s-1 and (a-2)*(b-2)-(r-2)==1
        k=(s-1)//2;N=c-l-l*k
        if s%2:
            odd+=1;assert N==(c-l)//2 and (a-1)//2*((b-1)//2)>=k
        else:
            even+=1;assert N==c//2 and (a-1)//2*((b-4)//2)>=k
            if len(examples)<8:examples.append((a,b,c,r))
        assert N>=3 and a-2>=2 and b-2>=3
        count+=1
print('ORDERED_CRITICAL_BAND a=4..100 b=a..1000',count,'odd_s',odd,'even_s',even,'even_examples',examples)
for t in range(1,10002):
    l=2*t;a=4*t+3;b=(2*t+1)*(8*t+1);s=a+b-2;c=l*s;r=l*(2*s-1)
    assert 4<=a<=b<=c<=(a-1)*(b-1) and s%2==0 and r==(a-2)*(b-2)+1
    assert r*(s+c)==a*b*c and (a-1)//2*((b-4)//2)>=(s-2)//2
print('EXPLICIT_EVEN_FAMILY t=1..10001',10001)
