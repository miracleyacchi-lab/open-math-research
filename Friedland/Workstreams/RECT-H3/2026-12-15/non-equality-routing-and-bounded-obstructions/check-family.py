from math import gcd
for n in range(201):
    s=735*n+47; P=5*s+3; W=s*(s-1)
    L=5*W; assert 3*P%7==0
    a=3*P//7; b=L+2-a; assert 3*b%7==0
    v=3*b//7-W; c=5*v; r=P*v; E= a*b-r
    assert 4<=a<=b<c<(a-1)*(b-1)
    assert r*(L+c)==a*b*c and r*L==c*E
    assert s*(L-s+1)<E<(s+1)*(L-s)
    assert v>=2 and 2*(s+1)<=a+1 and r>=2*(a+b-2) and b>=4*s+1
    assert r%a and r%b and r%c and r//gcd(r,c)>a and c//gcd(r,c)==5
    if n==0: print(dict(a=a,b=b,c=c,r=r,E=E,owners=P))
print("201 exact integer checks; symbolic proof is in PERFECT_MIXED.md.")
