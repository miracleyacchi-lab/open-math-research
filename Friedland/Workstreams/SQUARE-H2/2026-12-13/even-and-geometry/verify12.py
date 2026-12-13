#!/usr/bin/env python3
"""Read the actual selected factors and pivot traces back from the Lean sources."""
import ast, re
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

def replay(cards,sparse,i):
    arms=cards.split('namespace ResearchVerification.Friedland.SquareH2.RestrictedDirectJet',1)[1]
    body=arms.split(f'def data{i} : Data ',1)[1].split(f'def trace{i}',1)[0]
    h,t,j,e,f,p=map(int,body.split(':=')[0].split())
    m,r=h+2*j,t+3*j
    N=3*m*m
    assert t==h and e==0 and h==3+i//4 and j==i%4
    assert f==(3*h*h if j==3 else 0)
    arrays=[ast.literal_eval(v) for v in re.findall(r'#(\[[^\]]*\])',body)]
    assert len(arrays)==9 and not arrays[7]
    T=r*(3+2*m)+f+3*p
    sel=arrays[-1]
    assert len(sel)==N and len(set(sel))==N and all(0<=v<T for v in sel)
    assert f"def columns{i} (i : Fin {N}) : Fin {T}" in body
    assert f"(columnArray{i}[i.val]?.getD 0)%{T}," in body
    assert f"(origCode {h} {t} {j} {e} {f} {p}).symm ∘ columns{i}" in body
    X,Y,Z,dy,dz,py,pz=arrays[:7]
    assert [len(x) for x in arrays[:7]]==[3*r,r*m,r*m,r*m,r*m,p*m,p*m]
    for a in range(r):
        for b in range(m):
            k=a*m+b
            if a<t:
                assert Y[k]==Z[k]==int(a==b)
            elif b<h or (b-h)//2!=(a-t)//3:
                assert Y[k]==Z[k]==0
            if a<t or b>=h: assert dy[k]==dz[k]==0
    B=int(re.search(rf'activation \(sel{i} i\)≤\(i.val\+3-(\d+)\)/3',cards)[1])
    for k,u in enumerate(sel):
        activation=0 if u<r*(3+2*m)+f else 1+(u-r*(3+2*m)-f)//3
        assert activation<=max(0,k+3-B)//3
    trace=sparse.split(f'def sparseTrace{i} : List (Pivot {N}) :=',1)[1].split(']',1)[0]
    trace=[tuple(map(int,a)) for a in re.findall(r'⟨(\d+),(\d+),(\d+)⟩',trace)]
    assert len(trace)==N
    R=matrix(dict(data=arrays[:7],m=m,r=r,h=h,N=N,f=f,sel=sel))
    done=set()
    for a,b,u in trace:
        pivot=R[a].copy()
        assert pivot[b]*u%P==1 and b not in done and not done.intersection(pivot)
        for row in R:
            q=row.get(b,0)
            if not q:continue
            for l,v in pivot.items():
                val=(row.get(l,0)-q*u*v)%P
                if val:row[l]=val
                else:row.pop(l,None)
        done.add(b)
    assert len(done)==N and all(not r for r in R)
    print('PASS',i,N,'pivots',p+1,'prefixes')
    return N,p+1

def main():
    if not __debug__: raise RuntimeError('Assertions required')
    assert all(P%i for i in range(2,32))
    cards=Path('Cards.lean').read_text()
    sparse=Path('Sparse.lean').read_text()
    res=[replay(cards,sparse,i) for i in range(12)]
    print('ALL_OK',len(res),'pivots',sum(x for x,y in res),'prefixes',sum(y for x,y in res))
if __name__=='__main__':main()
