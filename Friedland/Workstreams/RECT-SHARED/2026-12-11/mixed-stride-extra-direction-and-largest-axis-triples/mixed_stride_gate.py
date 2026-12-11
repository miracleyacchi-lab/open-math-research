"""Strict gate only: arbitrary dimensions satisfying the proof."""
import sys
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'third-arrow-block-pencil-repair'))
from bridge_repair import bound,gate as old_gate
sys.path.insert(0,str(root/'laurent-stride-repair-and-all-axis-planes'))
from laurent_gate import params,laurent
def mixed(b,c):
    r,p,q,u,v=params(b,c)
    if not (2*u<p<=3*u and 2*q<v<=3*q):return False
    k=p-2*u;l=v-2*q;d,h=divmod(u,k);e,j=divmod(q,l);H=k-h;J=l-j
    if d!=e or min(h,H,j,J)<=0:return False
    W=d+2
    return h*J-max(bound(h,H,J,j,W),bound(j,J,H,h,W),bound(H,h,j,J,W),bound(J,j,h,H,W))<=r
if __name__=='__main__':
    for B in (300,600):
        C=Counter()
        for b in range(5,B+1):
            for c in range(b+1,2*b-2):
                old=old_gate(b,c) or laurent(b,c)[0];g=mixed(b,c)
                C['all']+=1;C['old']+=old;C['new_strict']+=g;C['union']+=old or g;C['added']+=g and not old
        print(B,dict(C))
