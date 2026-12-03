from screen import ceildiv,best,F

def fan1(a,b,c,r):
    if not(c<r<2*c and min(a,b)>=4):return False
    t=r-c;L=c-t;q=(a-1)*(b-1)+1-r;s=a+b-2
    k1=ceildiv(max(0,q),2);k2=ceildiv(max(0,q-s+2),2)
    return (L*k1+t*k2<=t and k1<=t and k2<=t-1 and k1<=((a-1)//2)*((b-1)//2) and k2<=((a-2)//2)*((b-2)//2))
def fanperfect(a,b,c,r):
    m,t=divmod(r,c);L=c-t;s=a+b-2
    if m<1 or not t or L<2 or r*(s+c)!=a*b*c or s%(m*(m+1)):return False
    K=s//(m*(m+1))
    if K<2 or t!=(K-1)*L:return False
    d=a*b-r
    if d!=(m+1)*(s-m):return False
    return ((a-m)//(m+1))*((b-m)//(m+1))>=K-int(m==1)

def route_example(m,T):
    A=(m+1)**2*T;K=(m+1)**2*T*T+m*T;B=m*(m+1)*K-2*m-A;L=m*A-(m+1)
    return A+m+1,B+m+1,K*L,((m+1)*K-1)*L,K,L
if __name__=='__main__':
    a1=[];a2=[];n1=n2=new=0
    for a in range(4,21):
     for b in range(a,41):
      for c in range(b,min(100,(a-1)*(b-1))+1):
        r=ceildiv(a*b*c,a+b+c-2);f1=any(fan1(*o,r) for o in [(a,b,c),(a,c,b),(b,c,a)]);f2=any(fanperfect(*o,r) for o in [(a,b,c),(a,c,b),(b,c,a)])
        n1+=f1;n2+=f2;new+=(f1 or f2) and best(a,b,c,r)>0
        if f1 and best(a,b,c,r)>0:a1.append((a*b*c,a,b,c,r))
        if f2 and best(a,b,c,r)>0:a2.append((a*b*c,a,b,c,r))
    print('FAN1_CERTIFIES',n1,'FAN_PERFECT_CERTIFIES',n2,'ADDITIONAL_OUTSIDE_CYCLE',new)
    print('SMALL_FAN1',sorted(a1)[:16]);print('SMALL_FANPERFECT',sorted(a2)[:16])
    for m in range(1,40):
     for T in range(1,41):
        a,b,c,r,K,L=route_example(m,T)
        assert 4<=a<=b<=c<=(a-1)*(b-1)
        assert r*(a+b+c-2)==a*b*c and r%c and fanperfect(a,b,c,r)
        assert a*b-r==(m+1)*(a+b-2-m)
    print('1560_PARAMETRIC_FAMILY_ARITHMETIC_CHECKS_PASSED')
