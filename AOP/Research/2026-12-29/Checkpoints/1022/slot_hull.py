"""Exact integer-hull test and optional constructive count types.
Arithmetic only. Requires actual central-only t0 THREE-aux source theorem.
No generic tensor defect from a rejected gate.
"""
from math import gcd
import argparse,json
def cd(n,d):
    assert d>0
    return -(-n//d)
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def dt(a,b):return a[0]*b[1]-a[1]*b[0]
def orient(a,b,c):return dt(sub(b,a),sub(c,a))
def hull(points):
    p=sorted(set(points))
    if len(p)<=1:return p
    def half(xs):
        h=[]
        for x in xs:
            while len(h)>=2 and orient(h[-2],h[-1],x)<=0:h.pop()
            h.append(x)
        return h
    return half(p)[:-1]+half(reversed(p))[:-1]
def candidates(a,b,X,Y,H,side):
    # Enumerate residues of y of smaller period by literal axis exchange.
    if a>b:return [(y,x)for x,y in candidates(b,a,Y,X,H,side)]
    g=gcd(a,b);A=a//g;B=b//g;points=[]
    for r in range(min(A,Y+1)):
        l=0;h=(Y-r)//A
        if side=='lower':
            K=(H-b*r)//a;h=min(h,K//B);j=(K-X)//B
            bot=lambda t:0
            top=lambda t:min(X,K-B*t)
        elif side=='upper':
            K=cd(H-b*r,a);l=max(l,cd(K-X,B));j=K//B
            bot=lambda t:max(0,K-B*t)
            top=lambda t:X
        else:raise ValueError(side)
        if l>h:continue
        for t in sorted(set((l,h,j,j+1))):
            if l<=t<=h:
                y=r+A*t
                points.extend(((bot(t),y),(top(t),y)))
    assert all(0<=x<=X and 0<=y<=Y and ((a*x+b*y<=H) if side=='lower' else (a*x+b*y>=H)) for x,y in points)
    return points
def inside(poly,z,c):
    if not poly:return False
    if len(poly)==1:return z==(c*poly[0][0],c*poly[0][1])
    if len(poly)==2:
        p,q=poly;v=sub(q,p);w=sub(z,(c*p[0],c*p[1]))
        return dt(v,w)==0 and 0<=sum(v[i]*w[i]for i in range(2))<=c*sum(t*t for t in v)
    return all(dt(sub(q,p),sub(z,(c*p[0],c*p[1])))>=0 for p,q in zip(poly,poly[1:]+poly[:1]))
def add_types(entries):
    d={}
    for x,n in entries:
        if n:d[x]=d.get(x,0)+n
    return sorted((x,n)for x,n in d.items())
def construct(poly,z,c,max_steps=None):
    """Optional unimodular triangle descent. No claim polynomial iteration bound."""
    assert inside(poly,z,c)
    if len(poly)==1:return [(poly[0],c)]
    if len(poly)==2:
        p,q=poly;v=sub(q,p);m=gcd(abs(v[0]),abs(v[1]));d=(v[0]//m,v[1]//m);w=sub(z,(c*p[0],c*p[1]))
        k=next(i for i in range(2)if d[i]);T,rem=divmod(w[k],d[k]);assert rem==0 and 0<=T<=c*m and w==(T*d[0],T*d[1])
        t,s=divmod(T,c)
        return add_types([((p[0]+t*d[0],p[1]+t*d[1]),c-s),((p[0]+(t+1)*d[0],p[1]+(t+1)*d[1]),s)])
    tri=next([poly[0],poly[i],poly[i+1]] for i in range(1,len(poly)-1) if inside([poly[0],poly[i],poly[i+1]],z,c))
    steps=0
    while True:
        p,q,r=tri;u=sub(q,p);v=sub(r,p);h=dt(u,v);assert h>0
        if h==1:
            w=sub(z,(c*p[0],c*p[1]));l=dt(w,v);m=dt(u,w);assert min(l,m,c-l-m)>=0
            return add_types([(p,c-l-m),(q,l),(r,m)])
        if max_steps is not None and steps>=max_steps:return None
        # Find an actual nontrivial lattice coset using either standard basis.
        for e in ((1,0),(0,1)):
            A=dt(e,v)%h;B=dt(u,e)%h
            if A or B:break
        else:raise AssertionError('nonunimodular sublattice')
        if A+B>h:A,B=h-A,h-B
        pnum=(A*u[0]+B*v[0],A*u[1]+B*v[1]);assert all(t%h==0 for t in pnum)
        z0=(p[0]+pnum[0]//h,p[1]+pnum[1]//h)
        assert z0 not in tri
        choices=[[x,y,z0]for x,y in zip(tri,tri[1:]+tri[:1]) if orient(x,y,z0)>0]
        tri=next(t for t in choices if inside(t,z,c));assert 0<orient(*tri)<h
        steps+=1
def gate(a,b,c,D,u,v,w,side,witness=False,max_steps=None):
    assert min(a,b)>=2 and min(c,D)>=1 and min(u,v,w)>=0 and side in ('lower','upper')
    P=a*b*D;H=P-w;X=b*(D-1);Y=a*(D-1)
    if H<=0:
        return {'side':side,'common_radial_full':True,'raw_independent':w==P and u==v==0}
    if D<2:return {'supported':None,'reason':'central consumer requires D>=2; use matrix local source'}
    Q=hull(candidates(a,b,X,Y,H,side))
    ok=inside(Q,(u,v),c)
    result={'side':side,'central_slot_method_pass':ok,'integer_hull':Q}
    if ok and witness:
        counts=construct(Q,(u,v),c,max_steps)
        if counts is None:result['witness_pending']=True
        else:
            assert sum(n for (x,y),n in counts)==c and sum(x*n for (x,y),n in counts)==u and sum(y*n for (x,y),n in counts)==v
            assert all(0<=x<=X and 0<=y<=Y and ((a*x+b*y<=H)if side=='lower'else(a*x+b*y>=H)) for (x,y),n in counts)
            result['counts']=counts
    return result
def fixed():
    tests=[(3,5,3,2,6,3,16,'lower',True),(3,5,3,2,9,3,16,'upper',True),
           (4,6,2,2,4,3,31,'lower',False),(4,6,2,2,4,3,31,'upper',False),
           (2,3,5,2,0,0,11,'lower',True),(2,3,7,2,21,14,0,'upper',True),
           (2,3,7,2,5,0,10,'lower',True),(40,40,3,3,153,204,40,'upper',True),
           (7,11,5,3,15,25,131,'lower',True)]
    for *p,want in tests:
        r=gate(*p,witness=True);assert r['central_slot_method_pass']==want and (not want or 'counts' in r),(p,r)
        print(json.dumps({'input':p,'result':r}))
    print('PASS fixed arithmetic fixtures',len(tests),'no tensor calculation')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('args',nargs='*',type=int);p.add_argument('--side',choices=['lower','upper']);p.add_argument('--witness',action='store_true');p.add_argument('--fixed',action='store_true');p.add_argument('--max-steps',type=int)
    z=p.parse_args()
    if z.fixed:fixed()
    else:
        assert len(z.args)==7 and z.side
        print(json.dumps(gate(*z.args,z.side,z.witness,z.max_steps)))
