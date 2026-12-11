"""New exact sufficient gate, using the earlier pinned attained lower bounds."""
import sys
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'third-arrow-block-pencil-repair'))
from bridge_repair import bound,gate as old_gate
sys.path.insert(0,str(root/'laurent-stride-repair-and-all-axis-planes'))
from laurent_gate import params,laurent
sys.path.insert(0,str(root/'mixed-stride-extra-direction-and-largest-axis-triples'))
from mixed_stride_gate import mixed as oldmixed
def bridge(u,p,v,q,S):
    return max(bound(u,p,v,q,S),bound(q,v,p,u,S),bound(p,u,q,v,S),bound(v,q,u,p,S))
def extgate(b,c):
    r,p,q,u,v=params(b,c);s=(p-1)//u+2
    if s<4 or not ((s-2)*u<p<=(s-1)*u and (s-2)*q<v<=(s-1)*q):return False,None
    k=p-(s-2)*u;l=v-(s-2)*q;d,h=divmod(u,k);e,j=divmod(q,l);H=k-h;J=l-j
    if d!=e or min(h,H,j,J)<=0:return False,None
    n=min(s+1,6,3+H//h);W=d*(s-3)+n-2;R=bridge(h,H,J,j,W)
    return h*J-R<=r,(s,d,h,H,j,J,n,W,R)
def make(s,m):
    n=min(s+1,6);M=s+n-5;C=M+1;U=C+1;R=(2*s-3)*U+2*C;N=s*U+C
    h=s+1+N*m;j=R*m;H=M*h;J=M*j+R;u=U*h;p=(s-2)*u+C*h;q=U*j+R;r=R*h;b=p+u;c=r-q;v=r-2*q
    assert (r,p,q,u,v)==params(b,c) and 5<=b<c<2*(b-1)
    assert r*(b+c+1)==3*b*c and extgate(b,c)[0]
    assert divmod(u,p-(s-2)*u)==(1,h) and divmod(q,v-(s-2)*q)==(1,j)
    assert (s-1)*u-p==h and (s-1)*q-v==j and (s-1)*h<u
    assert M>s-2 and r//u-s-1==s-3
    return b,c,r
if __name__=='__main__':
    for B in (300,600):
        C=Counter()
        for b in range(5,B+1):
            for c in range(b+1,2*b-2):
                old=old_gate(b,c) or laurent(b,c)[0] or oldmixed(b,c);g,_=extgate(b,c)
                C['total']+=1;C['old']+=old;C['new']+=g;C['union']+=old or g;C['added']+=g and not old
        print(B,dict(C))
    for s in range(4,101):
        for m in range(1,31):make(s,m)
    print('family arithmetic 2910 passed')
