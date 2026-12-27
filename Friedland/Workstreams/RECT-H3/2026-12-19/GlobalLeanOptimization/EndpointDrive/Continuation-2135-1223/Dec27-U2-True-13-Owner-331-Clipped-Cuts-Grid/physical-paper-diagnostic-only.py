from collections import Counter
def feasible(a,b,E,j):
    d,x=divmod(E+j,b)
    d+=1
    y=b-(x+1)
    need=j*d*(a-j-1)
    if not (2<=d<=a and 1+max(j+1-d,0)*(d-1)<=a and (not y or 1+max(j+2-d,0)*(d-1)<=a)):return False
    def capacities(q):
        V=min(a-d,max(0,a-1-max(0,j+1-q)*(d-1)))
        P=min(V,q,j);U=min(V,a-(j+1));H=min(V,P+U)
        return P,U,H
    return all(t<=x*u+y*v for t,u,v in zip((j*j,need,j*j+need),capacities(d),capacities(d-1)))
def bank(a,l,E,c,r,k):
    W=k-1+a-2;X=k*max(0,l-k+1-W)
    return (3<=k<=a and c+E<=r and E+(k+1)<=r and E<=k*(l-k+1)
    and 0<l<E and l<c and E*E<=k*l*(E-l) and E+l<k*l
    and max(0,c*l-(c-l)*(k*l-E))**2<=4*(c-l)*(max(0,r*l-c*E)+1)*(k*l-E-l)
    and W+k-1<l and (E+c)*l<=c*E and E*E*(l-W)<=X*(E-l)*l and
      (2*W*E+X*l<=(E+c)*l or ((E+c)**2+X**2)*l+4*W*X*l<=2*(E+c)*X*l+4*W*c*E))
def cut(a,l,E,c,r,k,w):
    q=r*w//c
    if (k-1)+(a-1)<=w:
        P=w*(E+l-w)
        lo=max(w,(max(0,1+r*w-P)+(c-l-1))//(c-l));hi=min(E,P//l);B=k*(l-w)
    else:
        lo=w;hi=E;B=k*max(0,l-w-k+1);q=min(q,E)
    v=max(lo,min(q,hi,max(0,E+c-B)//2))
    z=max(lo,q+1,min(hi,max(0,E-B)//2))
    return (lo>min(q,hi) or (E+c)*v+B*w<1+r*w+v*v+B*v) and (max(lo,q+1)>hi or E*z+B*w<z*z+B*z)
def clip(a,l,E,c,r,k):
    return (3<=k<=a and 2*(k-1)<=l-a+2 and l<c and l<=E and E+k+1<=r and E<=k*(l-k+1)
            and all(cut(a,l,E,c,r,k,w) for w in range(l)))
def by89(a,b,c,r):
    E=a*b-r;l=a+b-2
    if a>=7:
        for j in range(2,a-1):
            if feasible(a,b,E,j) and (bank(a,l,E,c,r,j+1) or clip(a,l,E,c,r,j+1)):return j
if __name__=='__main__':
    yes=Counter();no=Counter()
    for line in open('flex40.tsv'):
        a,b,c,r,k,*y=map(int,line.split())
        if by89(a,b,c,r):yes[a,k]+=1
        else:no[a,k]+=1
    print('absorbed',sum(yes.values()),yes)
    print('not absorbed',sum(no.values()),no)
    print('not absorbed k=2',sum(ct for (a,k),ct in no.items() if k==2))
