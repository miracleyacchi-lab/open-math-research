"""Independent finite accounting, not a substitute for Lean.
Runs on Python 3 without network, third-party packages or seed files."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys
def rank(a,b,c): return (a*b*c+a+b+c-3)//(a+b+c-2)
def wide(a,b,c,r):
    q=min(a,r//(c//2))
    return c%2==0 and q>=3 and 2*a*b<=2*r+q*(a+b-2)
def simple(a,b,c,r):
    return (b*c<=r+(r//a)*(b+c-2) or a*c<=r+(r//b)*(a+c-2)
            or a*b<=r+min(a//2,b//2,r//c)*(a+b-2) or wide(a,b,c,r))
def paid(a,b,c,r):
    if a<3 or c>=r or r>(a-1)*b: return False
    def price(u):
        h=r-c+(a-1)*u
        return (u*(c+u)+h-1)//h
    q,s=divmod((a-1)*b-r,a-2)
    return price(a-2)*q+price(s)<=b
def orient(a,b,c,r):
    return 1*paid(a,b,c,r)+2*paid(b,a,c,r)
def charge(a,b,r,q):
    L=a+b-2
    p=(q*(a*b-r)+L-1)//L
    if q==1: return p if p+(a-p)*(b-p)<=r else p+1
    if q==3: return p+int(p%3==0)
    return p+int(p%2==0)
def allowed(a,b,r,q,p):
    if q==1: return p<=a and p+(a-p)*max(0,b-p)<=r
    if max(0,q*a-p)*b>p*(a-2)+q*r:return False
    if q==2: return a<=b and 3<=p<a and p%2!=0
    if q==3: return (13<=a and 4<=p<=35 and p%3!=0 and
                     2*p<3*a and 2*p+10<=3*b)
    return (q==4 and 13<=a and 5<=p<=47 and p%2!=0 and
            p<2*a and p+9<=2*b)
def mosaic(a,b,c,r):
    cells=[]
    for q in range(1,5):
        p=charge(a,b,r,q)
        if allowed(a,b,r,q,p):cells.append((q,p))
    for q,p in cells:
        for u,v in cells:
            for m in range(4):
                n=max(0,c-u*m)//q
                if q*n+u*m==c and p*n+v*m<=r:
                    return (q,p,n,u,v,m)
def verify():
    rows=['a,b,lo,c,E,R,q,p,n,u,v,m']
    keys=Counter();projects=Counter(); kinds=Counter()
    for a in range(13,25):
        for b in range(a,65):
            L=a+b-2; limit=(a-1)*(b-1)-1
            for d in range(L+3,3*b+1):
                R=a*b-d; t=min(limit,R*L//d)
                if not b<t or t+5<2*L or rank(a,b,t)!=R: continue
                if simple(a,b,t,R) or wide(a,t,b,R) or wide(b,t,a,R): continue
                lo=max(2*L-5,(R-1)*L//(d+1)+1)
                assert b<lo<=t<=limit and rank(a,b,lo)==R
                assert t==limit or rank(a,b,t+1)>R
                tag='none'
                if orient(a,b,t,R):tag='tariff'
                elif (3*R)%t==0 or (4*R)%t==0: tag='height'
                else:
                    data=mosaic(a,b,t,R)
                    if data:
                        tag='mosaic'
                        q,p,n,u,v,m=data
                        assert q*n+u*m==t and p*n+v*m<=R
                        assert all(allowed(a,b,R,h,k) for h,k in [(q,p),(u,v)])
                        kinds[(int(m!=0),int(p*n+v*m<R))]+=1
                        rows.append(','.join(map(str,(a,b,lo,t,d,R,*data))))
                keys[tag]+=1;projects[tag]+=t-lo+1
    assert sum(keys.values())==32143 and sum(projects.values())==186431
    print('disjoint waterfall    endpoint_keys  incl_predecessors')
    for tag in ('tariff','height','mosaic','none'):
        print(f'{tag:<20s} {keys[tag]:>10d} {projects[tag]:>18d}')
    for ij in sorted(kinds):
        print('mosaic two_lots=%d unused_marks=%d count=%d'%(*ij,kinds[ij]))
    out=('\n'.join(rows)+'\n').encode()
    print('mosaic_only_csv_sha256',sha256(out).hexdigest())
    if len(sys.argv)>1:Path(sys.argv[1]).write_bytes(out)
if __name__=='__main__': verify()
