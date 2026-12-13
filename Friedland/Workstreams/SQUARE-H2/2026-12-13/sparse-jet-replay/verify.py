#!/usr/bin/env python3
"""Independently replay the sparse direct jet traces on literal original arms."""
import json
from pathlib import Path
P=1009
root=Path(__file__).resolve().parent
def matrix(x):
    X,Y,Z,dY,dZ,py,pz=x['data']
    h,m,r,f,N=x['h'],x['m'],x['r'],x['f'],x['N']
    arms=3+2*m;old=r*arms
    out=[]
    for i in range(N):
        a,b,c=i//(m*m),(i//m)%m,i%m;row={}
        for k,j in enumerate(x['sel']):
            if j<old:
                t,u=divmod(j,arms)
                xx,yy,zz=X[3*t+a],Y[t*m+b]+dY[t*m+b],Z[t*m+c]+dZ[t*m+c]
                val=(yy*zz if u==a else 0) if u<3 else ((xx*zz if u-3==b else 0) if u<3+m else (xx*yy if u-3-m==c else 0))
            elif j<old+f:
                val=int(b<h and c<h and j-old==a*h*h+b*h+c)
            else:
                t,u=divmod(j-old-f,3);val=py[t*m+b]*pz[t*m+c] if u==a else 0
            if val%P:row[k]=val%P
        out.append(row)
    return out
def main():
    data=json.loads((root.parent/'restricted-direct-jet'/'audit.json').read_text())['profiles']
    traces=json.loads((root/'audit.json').read_text())['profiles']
    for x,c in zip(data,traces,strict=True):
        R=matrix(x);done=set();ops=peak=0
        for i,j,u in c['trace']:
            pivot=R[i].copy()
            assert pivot.get(j,0)*u%P==1 and j not in done and not done.intersection(pivot)
            for k,row in enumerate(R):
                q=row.get(j,0)
                if not q:continue
                out=row.copy()
                for l,v in pivot.items():
                    val=(out.get(l,0)-q*u*v)%P
                    if val:out[l]=val
                    else:out.pop(l,None)
                    ops+=1
                R[k]=out
            done.add(j);peak=max(peak,len(pivot))
        assert len(done)==x['N'] and all(not r for r in R)
        assert ops==c['sparseAdditions'] and peak==c['newPeak']
        print('PASS',x['h'],x['j'],x['N'],ops,peak,flush=True)
    print('ALL_OK',len(traces))
if __name__=='__main__':main()
