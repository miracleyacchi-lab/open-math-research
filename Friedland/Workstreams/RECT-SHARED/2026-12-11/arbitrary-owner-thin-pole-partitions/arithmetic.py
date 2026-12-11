from math import gcd

def oldgate(b,c,r):
    for x,y in [(b,c),(c,b)]:
        G=gcd(r,x)
        if (r//G)*(2*G*(x+1)//(3*x-r))//2>=y:
            return True
    return False

for g in range(2,10002):
    N=8*g-4;e=12*g-4;t=3*g-1;b=g*e;c=N*t;r=3*g*N
    assert 5<=b<c<2*(b-1)
    assert r*(b+c+1)-3*b*c==r<b+c+1
    assert (3*b*c+b+c)//(b+c+1)==r
    assert 2*b*c%r and not oldgate(b,c,r)
    assert 3*N*t+3*g*e+3-3*e*t==3
    N=15*g-8;e=20*g-9;t=4*g-1;b=g*e;c=N*t;r=4*g*N
    assert 4<=b<c<3*(b-1)
    assert r*(b+c+2)-4*b*c==r<b+c+2
    assert (4*b*c+b+c+1)//(b+c+2)==r
    assert 2*b*c%r
    assert (4*N-e)*t+4*g*e+4==3*e*t
print("20000 arithmetic family checks passed")
