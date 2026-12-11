"""Reproduce arithmetic comparison using the pinned earlier scripts, unchanged."""
import sys
from pathlib import Path
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'general-bridge-rank-and-symbolic-cross'))
from bridge_improved import balcost
# Avoid import conflict if called as scan.py.
import importlib.util
spec=importlib.util.spec_from_file_location("prior_scan",root/'multipole-cokernel-and-exact-partial-rank'/'scan.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
def params(b,c,r):
    p=r-b;q=r-c;u=2*b-r;v=2*c-r;k=p-u;l=v-q
    d,h=divmod(u,k);f,j=divmod(q,l)
    return d,f,h,k-h,j,l-j,r*(b+c+1)-3*b*c
def gate(b,c,r):
    try:d,f,h,H,j,J,sigma=params(b,c,r)
    except ZeroDivisionError:return False,None
    if d!=0 or f!=0 or h<=0 or not 3*h<=2*H<4*h or not 0<j<J<2*j:return False,None
    k=H-h;w=J-j;D=balcost(k,h-k,w,j-w)
    return D<=sigma,D
def profile(b,c):
    old,new,ext,r=mod.profile(b,c)
    return old or new or ext,r
if __name__=='__main__':
    prev=extra=0;rows=[]
    for b in range(5,301):
        for c in range(b+1,2*b-2):
            old,r=profile(b,c);good,D=gate(b,c,r);prev+=old;extra+=good and not old
            if not old and good:rows.append((b,c,r,D))
    print('prior',prev,'added',extra,'union',prev+extra,'outside',44252-prev-extra)
    print('added defects', sorted(set(x[-1] for x in rows)))
