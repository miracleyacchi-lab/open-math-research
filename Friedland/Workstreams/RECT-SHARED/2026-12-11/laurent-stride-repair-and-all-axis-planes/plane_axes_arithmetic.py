"""Exact arithmetic of the axis-permuted plane criterion (no finite rank proof)."""
from collections import Counter
def criterion(a,b,c,axis):
    ds=[a,b,c];d=ds.pop(axis);x,y=sorted(ds);assert not d%2
    r=(a*b*c+a+b+c-3)//(a+b+c-2);sig=r*(a+b+c-2)-a*b*c
    g=d//2;n,t=divmod(r,g);L=x+y-2
    assert 2<=n<=2*x-2 and n<y
    def f(N):
        if N>=2*x:return 0
        if N>=x:return max(0,max(0,y-N)*(2*x-N)-(r-N)*min(2,2*x-N))
        U,F=x-N,y-N;B=U*F
        return max(0,2*B+N*F+U*N-2*(r-N),B+U+F-(r-N))
    defect=(g-t)*f(n)+t*f(n+1)
    assert (defect==0)==(sig>=t*L+g*n*max(0,n-x))
    if sig==0:assert (defect==0)==(t==0 and y<=d+x-2)
    if axis==2:assert n<x and (defect==0)==(sig>=t*L)
    return r,defect,n,t,sig
if __name__=='__main__':
    C=Counter()
    for a in range(4,25):
        for b in range(a,41):
            for c in range(b+1,min((a-1)*(b-1),3*b+1)):
                vals=[criterion(a,b,c,i) if not d%2 else None for i,d in enumerate([a,b,c])]
                hits=[v is not None and v[1]==0 for v in vals]
                C['formats']+=1;C['axis0']+=hits[0];C['axis1']+=hits[1];C['axis2']+=hits[2];C['any']+=any(hits);C['any_not_axis0']+=any(hits) and not hits[0]
    print(dict(C))
    count=0
    for a in range(5,32,2):
        for b in range(a,80,2):
            if a*b%3:continue
            c=2*a*b//3-a-b+2
            assert c%2==0 and b<c<(a-1)*(b-1)
            r,defect,n,t,sig=criterion(a,b,c,2)
            assert r==3*c//2 and defect==t==sig==0
            count+=1
    print('ODD FAMILY',count)
