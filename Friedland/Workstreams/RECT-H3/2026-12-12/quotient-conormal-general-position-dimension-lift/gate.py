def bound(d,b,c,m):
    L=d+c-2;D=d*c-m;s=D-L
    if min(d,c)<4 or not 1<=s<=L-2:return None
    if b>=m:return m*(b+L)
    k=m-b;q,e=divmod(m,k)
    return b*d*c-m*s+(k-e)*min(D,q*s)+e*min(D,(q+1)*s)
def gate(a,b,c,r):
    return any(bound(x,y,z,r)==a*b*c for x,y,z in ((a,c,b),(a,b,c),(b,a,c)))
