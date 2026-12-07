from scan import parameters

def audit(t):
    a=8*t+8;d=a//2-1;m=12*t+21
    s,r,h,k,W,e=parameters(d,m)
    assert t>=4 and (s,h,k,W,e)==(4*t+4,3*t+3,3,9*t+18,t)
    assert h*h-e*W==9 and h*h-k-e*W==6
    assert r==s*W+3 and m>=a and m<(a-1)*(m-1)
    assert W%3==0 and 3*(W//6)>=s
    c=min(d,2*(e+1));assert c*3==6+6*e
    # Prior individually targeted blocks, even if all three core labels
    # are used, need at least width four per pair receiving no core label.
    assert 4*(s-3)>W
for t in range(4,10004):audit(t)
print('FAMILY_ARITHMETIC_PASS t=4..10003, 10000 exact checks')
for t in (4,5,10,100,1000):
    d=4*t+3;m=12*t+21;s,r,h,k,W,e=parameters(d,m)
    print('t',t,'a,m,r',2*s,m,r,'h,k,W,e',h,k,W,e,'lanes capacity',3*(W//6))
