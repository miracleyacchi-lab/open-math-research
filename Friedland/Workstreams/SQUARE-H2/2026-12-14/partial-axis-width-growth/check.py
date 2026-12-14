#!/usr/bin/env python3
"""Exact small unmarked-border certificates and arithmetic seed comparison.
No full square certificates; modular matrices are at most 48 columns here.
"""
from itertools import product
import json
from pathlib import Path
P=1009

def ceil(n,d):return -(-n//d)
def rankcrit(a,m):return ceil(a*m*m,a+2*m-2)
def slack(a,m):return rankcrit(a,m)*(a+2*m-2)-a*m*m

def eligible(a,m,s):return m>=a>=s and (s>=4 and s%2==0 or s>=7 and s%2==1)
def req(a,m,s):
    return ceil(s*(2*m-s+2),4)+ceil((a-s)*(4*m+4-s),4)
def gate(a,m):
    r=rankcrit(a,m);s=rankcrit(a,m+2)-r
    return eligible(a,m,s) and r>=req(a,m,s)
def seed(a,m):return m in (a,a+1) or m>=a+2 and rankcrit(a,m)<rankcrit(a,m-2)+a

def lcg(seed):
    state=seed
    while True:
        state=(1664525*state+1013904223)%2**32
        yield (state>>16)%7

def kron(x,v):return [u*w for u in x for w in v]
def outer(x,y):return [u*v for u in x for v in y]
def unit(n,i):return [int(i==j) for j in range(n)]

def small_matrix(n,d,seed):
    stream=lcg(seed);v=lambda k:[next(stream) for _ in range(k)]
    rows=[]
    for _ in range(4+d):
        Y,y,Z,z=v(2),v(2),v(2),v(2)
        g=outer(Y,z)+outer(y,Z)+outer(Y,Z)
        rows += [kron(unit(n,i),g) for i in range(n)]
    for _ in range(ceil(n*(8-d),4)):
        x,y,z=v(n),v(2),v(2)
        for i in range(2):
            e=unit(2,i)
            rows += [kron(x,outer(e,z)+[0]*8),kron(x,[0]*4+outer(y,e)+[0]*4)]
    return rows

def echelon(A):
    B=[list(map(lambda x:x%P,row)) for row in A];n=len(B);m=len(B[0]);ids=list(range(n));r=0
    for j in range(m):
        z=next((i for i in range(r,n) if B[i][j]),None)
        if z is None:continue
        B[r],B[z]=B[z],B[r];ids[r],ids[z]=ids[z],ids[r]
        u=pow(B[r][j],-1,P);B[r]=[x*u%P for x in B[r]]
        for i in range(r+1,n):
            q=B[i][j]
            if q:B[i]=[(x-q*y)%P for x,y in zip(B[i],B[r])]
        r+=1
        if r==n:break
    return r,ids[:r]

def det(A):
    # Reverse COLUMN elimination, independent of the pivot search above.
    A=[list(map(lambda x:x%P,row)) for row in A];d=1;n=len(A)
    assert all(len(row)==n for row in A)
    for j in range(n-1,-1,-1):
        z=next((i for i in range(j,-1,-1) if A[j][i]),None)
        if z is None:return 0
        if z!=j:
            d=-d
            for row in A:row[z],row[j]=row[j],row[z]
        u=A[j][j];d=d*u%P;v=pow(u,-1,P)
        for i in range(j):
            f=A[j][i]*v%P
            for k in range(j):A[k][i]=(A[k][i]-f*A[k][j])%P
    return d%P

# Four types requiring actual small certificates. d=2 is symbolic;
# no-saving groups use two coordinate old points per slice and corner evaluations.
CERT_TYPES=((4,1),(2,3),(3,3),(4,3))
CERT_SEEDS={}
def certificates():
    for n,d in CERT_TYPES:
        for sd in range(1,101):
            A=small_matrix(n,d,sd);r,ids=echelon(A)
            if r==12*n:
                val=det([A[i] for i in ids]);assert val
                print('CERT',n,d,'seed',sd,'rows',len(A),'rank',r,'det',val,'row_ids',ids)
                CERT_SEEDS[n,d]=sd;break
        else:raise AssertionError((n,d))

def arithmetic():
    axes=range(8,102);all_seeds=removed=dim_ok=even_removed=odd_removed=0
    # Rank parity correction stabilizes once a(a-2)^2 <= 2m+a-2.
    for a in axes:
        c=a*(a-2)**2;end=max(a+1,ceil(c-a+2,2)+2)
        for m in range(a+2,end+1):
            if not seed(a,m):continue
            all_seeds+=1;s=rankcrit(a,m)-rankcrit(a,m-2);r=rankcrit(a,m-2)
            d=slack(a,m)-slack(a,m-2)
            assert d==4*r+s*(a+2*m-2)-a*(4*(m-2)+4)
            dim_ok+=d>=0
            if gate(a,m-2):
                assert d>=0
                removed+=1;even_removed+=a%2==0;odd_removed+=a%2==1
    print('ALL_WIDTH_SEEDS a=8..101 (excluding a,a+1)',all_seeds,'dimension_possible',dim_ok,'removed',removed,'odd',odd_removed,'even',even_removed)
    # Congruence proof regression; not the proof premise.
    count=0
    for a in range(13,20001):
        e0=(-9*a*a-6*a-4)%27;e2=(-9*a*a-30*a-16)%27
        assert rankcrit(a,a)==(9*a*a+6*a+4+e0)//27
        assert rankcrit(a,a+2)==(9*a*a+30*a+16+e2)//27
        assert 27*(slack(a,a+2)-slack(a,a))==3*a*(e2-e0)+2*(e2+e0)+40
        if a%9 in (1,2,4,5,6):
            assert gate(a,a) and seed(a,a+2);count+=1
    print('CUBE_TO_PLUS2_CONGRUENCE',count)
    inputs=Path(__file__).with_name('anchors.json')
    if inputs.exists():
        pairs=[tuple(z[:2]) for z in json.loads(inputs.read_text())]
        assert len(pairs)==len(set(pairs))==107
        out=[(a,m,rankcrit(a,m)-rankcrit(a,m-2),rankcrit(a,m-2)-req(a,m-2,rankcrit(a,m)-rankcrit(a,m-2))) for a,m in pairs if m>=a+2 and gate(a,m-2)]
        print('107_ANCHORS_ELIGIBLE_PREDECESSOR',len(out),out)

if __name__=='__main__':
    certificates();arithmetic()
