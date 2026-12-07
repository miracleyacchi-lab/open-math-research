"""Exact literal derivative checks of the pair-block theorem. No floating point."""
import numpy as np
from itertools import product

def pos(x):return max(0,x)
def corank(b,c,t,E):
    if t==0:return 2*pos(b*c-E)
    if t==1:return pos((b-1)*(c-1)-E)+pos(b*c-1-E)
    if t>=min(c,2*b):return 0
    if t<=b:return pos(2*b*c-t*(b+c)-2*E)
    n=2*b-t
    if n==1:return pos(c-t-E)
    return pos(n*(c-t)-2*E)

def unit(n,i):
    a=np.zeros(n,dtype=np.int64);a[i]=1;return a

def witness(b,c,t):
    """Return t actual pure points and ordered rank-one evaluation pairs."""
    B=[unit(b,i) for i in range(b)];C=[unit(c,i) for i in range(c)]
    # If t>=c, first c columns cover C. If t>=2b, first 2b pairs cover A⊗B.
    j0=min(t,c,2*b)
    marks=[(np.array([1,j+1]), B[j%b], C[j]) for j in range(j0)]
    marks += [(np.array([1,j+1]),B[0],C[0]) for j in range(j0,t)]
    out=[]
    if t==0:return marks,list(product(B,C))
    if t==1:
        out=list(product(B[1:],C[1:]))
        out += [(B[0],z) for z in C[1:]]+[(y,C[0]) for y in B[1:]]
        return marks,out
    if t>=min(c,2*b):return marks,out
    # Kill one two-column rectangle of scalar cells with distinct slice directions.
    def cyc_rows(rows,cols):
        n=len(rows)
        for j in range(n):
            out.append((B[rows[j]]+B[rows[(j+1)%n]], C[cols[0]]+(j+1)*C[cols[1]]))
    def cyc_cols(rows,cols):
        n=len(cols)
        for j in range(n):
            out.append((B[rows[0]]+(j+1)*B[rows[1]], C[cols[j]]+C[cols[(j+1)%n]]))
    if t>b:
        rows=list(range(t-b,b));cols=list(range(t,c));n=len(rows)
        if n==1:return marks,[(B[rows[0]],C[j]) for j in cols]
        for i in range(0,len(cols)-1,2):cyc_rows(rows,cols[i:i+2])
        if len(cols)%2:
            z=C[cols[-1]]
            for i in range(0,n-1,2):out.append((B[rows[i]]+B[rows[i+1]],z))
            if n%2:out.append((B[rows[-1]],z))
        return marks,out
    # t<=b: first fill 2-dimensional core cells.
    out=list(product(B[t:],C[t:]));rows=list(range(t));cols=list(range(t))
    U=list(range(t,b));V=list(range(t,c))
    for i in range(0,len(V)-1,2):cyc_rows(rows,V[i:i+2])
    for i in range(0,len(U)-1,2):cyc_cols(U[i:i+2],cols)
    leftR=leftC=None
    if len(V)%2:
        for i in range(0,t-1,2):out.append((B[i]+B[i+1],C[V[-1]]))
        if t%2:leftR=(t-1,V[-1])
    if len(U)%2:
        # Pair in reverse order to leave marked column 0 if t is odd.
        rev=cols[::-1]
        for i in range(0,t-1,2):out.append((B[U[-1]],C[rev[i]]+C[rev[i+1]]))
        if t%2:leftC=(U[-1],0)
    if leftR and leftC:
        i,j=leftR;l,k=leftC
        out.append((B[i]+B[l],C[j]+C[k]))
    elif leftR or leftC:
        i,j=leftR or leftC;out.append((B[i],C[j]))
    return marks,out

class Echelon:
    def __init__(self,n,p,reverse=False):self.n=n;self.p=p;self.rows={};self.reverse=reverse
    def add(self,row):
        a=np.array(row,dtype=np.int64)%self.p
        for j in sorted(self.rows,reverse=self.reverse):
            if a[j]:a=(a-a[j]*self.rows[j])%self.p
        nz=np.flatnonzero(a)
        if not len(nz):return
        j=int(nz[-1] if self.reverse else nz[0]);self.rows[j]=a*pow(int(a[j]),-1,self.p)%self.p
    def rank(self):return len(self.rows)

def pure_rows(x,y,z):
    a,b,c=len(x),len(y),len(z)
    for i in range(a):yield np.einsum('i,j,k->ijk',unit(a,i),y,z).ravel()
    for j in range(b):yield np.einsum('i,j,k->ijk',x,unit(b,j),z).ravel()
    for k in range(c):yield np.einsum('i,j,k->ijk',x,y,unit(c,k)).ravel()

def first_rows(a,y,z):
    for i in range(a):yield np.kron(unit(a,i),np.kron(y,z))

def run_local(p,reverse=False):
    cases=prefix=0
    for b in range(2,8):
      for c in range(b,10):
       for t in range(c+3):
        marks,ev=witness(b,c,t);n=2*b*c;R=Echelon(n,p,reverse)
        for x,y,z in marks:
            for row in pure_rows(x,y,z):R.add(row)
        assert n-R.rank()==corank(b,c,t,0),(p,b,c,t,0,n-R.rank(),corank(b,c,t,0))
        cases+=1;prefix+=1
        for e,(y,z) in enumerate(ev,1):
            for row in first_rows(2,y,z):R.add(row)
            assert n-R.rank()==corank(b,c,t,e),(p,b,c,t,e,n-R.rank(),corank(b,c,t,e))
            prefix+=1
        assert R.rank()==n,(p,b,c,t,'incomplete')
    print('LOCAL_EXPLICIT',p,'reverse',reverse,'cases',cases,'prefix_checks',prefix,flush=True)

def global_test(p,reverse=False):
    rng=np.random.default_rng(731207+p);tests=0;retry=0
    # Odd/even axes, unequal groups, overmarked pairs, t=0,1,2, and mixed first arms.
    cases=[(3,5,[0,1,2],None,0),(3,6,[1,4,5],None,2),(4,7,[2,5,7],None,0),
           (3,6,[0,1],2,1),(4,6,[3,4],0,2),(4,8,[5,6],3,1),
           (5,7,[2,3,4],None,1),(5,9,[6,7],1,3),(6,9,[5,8,9],None,0),
           (5,8,[0,0,1],None,1),(4,9,[6,7],4,0),(3,5,[1],1,2)]
    for _ in range(35):
        b=int(rng.integers(2,6));c=int(rng.integers(b,9));ng=int(rng.integers(1,4));ts=list(map(int,rng.integers(0,c+2,ng)));t0=int(rng.integers(0,b+2)) if rng.integers(2) else None;h=int(rng.integers(0,4));cases.append((b,c,ts,t0,h))
    for b,c,ts,t0,h in cases:
        a=2*len(ts)+(t0 is not None);r=sum(ts)+(t0 or 0)+h
        expected=sum(corank(b,c,t,r-t) for t in ts)
        if t0 is not None:expected+=pos(pos(b-t0)*pos(c-t0)-(r-t0))
        for attempt in range(3):
            R=Echelon(a*b*c,p,reverse)
            for i,t in enumerate(ts+([] if t0 is None else [t0])):
                for j in range(t):
                    x=np.zeros(a,dtype=np.int64);x[2*i:min(2*i+2,a)]=rng.integers(1,p,min(2*i+2,a)-2*i)
                    y=rng.integers(1,p,b);z=rng.integers(1,p,c)
                    for row in pure_rows(x,y,z):R.add(row)
            for j in range(h):
                y=rng.integers(1,p,b);z=rng.integers(1,p,c)
                for row in first_rows(a,y,z):R.add(row)
            got=a*b*c-R.rank()
            assert got>=expected,(p,b,c,ts,t0,h,got,expected)
            if got==expected:break
            retry+=1
        else:raise AssertionError((p,b,c,ts,t0,h,got,expected))
        tests+=1
    print('GLOBAL_LITERAL',p,'reverse',reverse,'cases',tests,'retries',retry,flush=True)

if __name__=='__main__':
    for p,reverse in [(101,False),(1009,True)]:run_local(p,reverse)
    for p,reverse in [(1009,False),(1013,True)]:global_test(p,reverse)
