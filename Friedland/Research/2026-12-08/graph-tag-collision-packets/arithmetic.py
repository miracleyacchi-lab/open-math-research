def check(a,m,r,G,D,v,t,p,q,s):
    H=m*m-r;h=m-1;w=3*H//2-h*(m+v);b=h*t-H
    assert a==3*G+2*D and a<=m<=(a-1)*(m-1)
    assert a*m*m==r*(a+2*m-2) and H%2==0
    assert m%3==0 and 1<=v<=m//6 and r>=m*(m+2-2*v)//3
    assert r==G*(m+v)+D*t and 2<=t<=m
    assert t==2*p+3*q+s and b==p+3*q and min(p,q,s)>=0
    assert t>=6 and b>=6 and q>0
    assert w>0 and G*w==D*b
    Q=D*q;P=D*(p+q);assert Q<=G*(w//2) and 2*Q+P==G*w
    left=[w]*G
    for _ in range(Q):
        i=max(range(G),key=left.__getitem__);assert left[i]>=2;left[i]-=2
    assert sum(left)==P and min(left)>=0
    tau=(H+h-1)//h
    assert h*tau-H>tau//2
    print(a,m,r,'H,h',H,h,'w,b',w,b,'packets 2/1',Q,P,'forest tau,b',tau,h*tau-H,'PASSED')
if __name__=='__main__':
    check(119,171,7581,35,7,20,128,28,24,0)
    check(377,465,62465,117,13,32,332,42,82,2)
