"""Perfect actual width2 paired-strip support gate, optional odd width1 slot.
Integer arithmetic only. Uses accepted lattice polygon IDP; not general rank defect.
"""
from math import gcd
from slot_hull import cd,hull,inside,construct
import argparse,json

def egcd(a,b):
    if not b:return a,1,0
    g,x,y=egcd(b,a%b)
    return g,y,x-(a//b)*y

def endpoints(a,b,t,H):
    G=a+b-2;d=gcd(a,b);A=a//d;B=b//d;e=gcd(G,d)
    if (2*H)%e:return []
    step=d//e
    s0=0 if step==1 else ((2*H//e)*pow(G//e,-1,step))%step
    points=[]
    for s in range(s0,min(a,b,t)+1,step):
        z=2*H-G*s
        if z<0:continue
        assert z%d==0
        ell=max(0,2-s)
        x0=0 if B==1 else ((z//d)*pow(A,-1,B))%B
        y0=(z//d-A*x0)//B
        lo=max(cd(ell-x0,B),cd(y0-(a-s),A));hi=min((b-s-x0)//B,(y0-ell)//A)
        if lo>hi:continue
        for k in {lo,hi}:points.append((s,x0+B*k,y0-A*k))
    assert all(s>=0 and s<=t and x>=0 and y>=0 and 2<=s+x<=b and 2<=s+y<=a and G*s+a*x+b*y==2*H for s,x,y in points)
    return sorted(set(points))

def solve(a,b,c,t,u,v,w,*,witness=False,max_steps=None):
    assert min(a,b)>=2 and c>=1 and min(t,u,v,w)>=0
    G=a+b-2;P=a*b;n=t+w;H=P-n
    if c*n+t*G+a*u+b*v!=c*P:return {'paired_perfect_method_pass':False,'reason':'not raw perfect'}
    if H==0:return {'paired_perfect_method_pass':True,'common_radial_full':True}
    assert H>0
    m,odd=divmod(c,2)
    options=[]
    if not odd:options=[(0,0,0)]
    else:
        if H%a==0:options.append((0,H//a,0))
        if H%b==0:options.append((0,0,H//b))
        if H==G and t>=1:options.append((1,0,0))
    T=endpoints(a,b,t,H) if m else []
    if m and T:
        p0=T[0];d,alpha,beta=egcd(a,b);e=gcd(G,d)
        V1=(d//e,-alpha*(G//e),-beta*(G//e));V2=(0,b//d,-a//d)
        def coord(z,scale=1):
            rest=tuple(z[i]-scale*p0[i]for i in range(3))
            assert (G*rest[0]+a*rest[1]+b*rest[2])==0
            K,r=divmod(rest[0],V1[0]);assert r==0
            J,r=divmod(rest[1]-K*V1[1],V2[1]);assert r==0 and rest[2]==K*V1[2]+J*V2[2]
            return (K,J)
        def back(p):return tuple(p0[i]+p[0]*V1[i]+p[1]*V2[i]for i in range(3))
        Q=hull([coord(z)for z in T])
    else:Q=[]
    for unit in options:
        z=tuple(x-y for x,y in zip((t,u,v),unit))
        if min(z)<0:continue
        if m==0:
            if any(z):continue
            return {'paired_perfect_method_pass':True,'unit':unit,'binary_blocks':0}
        if not Q:continue
        assert G*z[0]+a*z[1]+b*z[2]==2*m*H
        pz=coord(z,m)
        if not inside(Q,pz,m):continue
        out={'paired_perfect_method_pass':True,'unit':unit if odd else None,'binary_blocks':m,'plane_origin':p0,'plane_basis':[V1,V2],'integer_hull':Q}
        if witness:
            counts=construct(Q,pz,m,max_steps)
            if counts is None:out['witness_pending']=True
            else:
                types=[(back(p),r)for p,r in counts]
                assert sum(r for p,r in types)==m
                assert all(sum(p[i]*rfor for p,rfor in types)==z[i] for i in range(3))
                assert all(0<=s<=t and 2<=s+x<=b and 2<=s+y<=a and G*s+a*x+b*y==2*H for (s,x,y),r in types)
                out['binary_types']=types
        return out
    return {'paired_perfect_method_pass':False,'reason':'not in paired binary integer hull (unit options tried)','integer_hull':Q}
def fixed():
    tests=[(6,7,4,1,5,5,22,True),(4,6,6,2,8,4,10,True),
           (3,4,3,1,6,1,2,True),(3,3,3,3,0,0,2,True),
           (4,6,2,1,0,0,19,False),(3,5,1,0,2,0,9,True),
           (2,3,2,1,0,0,0,False)]
    for *p,want in tests:
        z=solve(*p,witness=True);assert z['paired_perfect_method_pass']==want,(p,z)
        print(json.dumps({'input':p,'result':z}))
    print('PASS fixed arithmetic fixtures',len(tests),'no tensor calculation')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('args',nargs='*',type=int);p.add_argument('--fixed',action='store_true');p.add_argument('--witness',action='store_true');p.add_argument('--max-steps',type=int)
    z=p.parse_args()
    if z.fixed:fixed()
    else:
        assert len(z.args)==7
        print(json.dumps(solve(*z.args,witness=z.witness,max_steps=z.max_steps)))
