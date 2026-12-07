"""Independent literal sparse tangent rank (no quotient or collision formulas)."""
from verify import np,test
import time

def literal_rank(s,m,p,pi,T,U,V):
    S=s-1;k=m-S;a=2*s
    # Order the actual tensor coordinates to pivot new-new first, then strips, then core.
    coords=sorted([(i,j,h) for i in range(a) for j in range(m) for h in range(m)],key=lambda q:(int(q[1]>=S)+int(q[2]>=S),q[0],q[1],q[2]))
    col={q:t for t,q in enumerate(coords)};P={}
    def addrow(x,y,z):
        d={col[i,j,h]:int(v*w*b)%p for i,v in x for j,w in y for h,b in z if int(v*w*b)%p}
        while d:
            key=max(d);c=d[key];row=P.get(key)
            if row is None:
                f=pow(c,-1,p);P[key]={i:v*f%p for i,v in d.items()};return
            for i,v in row.items():
                w=(d.get(i,0)-c*v)%p
                if w:d[i]=w
                elif i in d:del d[i]
    def add(x,y,z):
        for i in range(a):addrow([(i,1)],y,z)
        for j in range(m):addrow(x,[(j,1)],z)
        for h in range(m):addrow(x,y,[(h,1)])
    for i in range(s):
        for t in range(k):
            x=[(2*i,1),(2*i+1,int(T[i,t]))];y=[(j,int(v)) for j,v in enumerate(U[i,t])]+[(S+t,1)];z=[(j,int(v)) for j,v in enumerate(V[i,t])]+[(S+int(pi[i,t]),1)];add(x,y,z)
    before=len(P);add([(2*i,1) for i in range(s)],[(0,1)],[(0,1)])
    assert len(P)==a*m*m,(s,m,p,len(P),a*m*m)
    return before,len(P)

if __name__=='__main__':
    for p in (10007,10009):
        for s,m in [(3,12),(4,33),(4,34)]:
            start=time.monotonic()
            for retry in range(20):
                try:_,_,_,pi,T,U,V=test(s,m,p,202612070+s*100+m+retry);break
                except AssertionError:pass
            else:raise RuntimeError((s,m,p,'retry limit'))
            pre,r=literal_rank(s,m,p,pi,T,U,V)
            print(f'p={p} format={2*s}x{m}x{m} rank_before_mixed={pre} rank={r}/{2*s*m*m} seconds={time.monotonic()-start:.3f} retry={retry}',flush=True)
    print('PASS')
