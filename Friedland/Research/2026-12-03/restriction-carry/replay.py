"""Standalone Python standard-library check of literal width-three endpoint certificates."""
from pathlib import Path
import json

def rank(cols,p):
    # Row elimination on transpose, entirely Python integer arithmetic.
    A=[[v%p for v in c] for c in cols]; k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None: continue
        A[i],A[k]=A[k],A[i]; w=pow(A[k][j],-1,p)
        A[k]=[(x*w)%p for x in A[k]]
        for i in range(k+1,len(A)):
            if A[i][j]:
                w=A[i][j]; A[i]=[(x-w*y)%p for x,y in zip(A[i],A[k])]
        k+=1
        if k==len(A):break
    return k

def check(case,P):
    a,b=case['a'],case['b']; t=3; p=4; cols=[]
    A=[[int(i==j) for i in range(a)] for j in range(a)]
    B=[[int(i==j) for i in range(b)] for j in range(b)]
    Z=[[int(i==j) for i in range(t)] for j in range(t)]
    def add(x,y,z):cols.append([v*w*s for v in x for w in y for s in z])
    for i,(x,z) in enumerate(zip(case['x'],case['z'])):
        for v in A:add(v,B[i],z)
        for w in B:add(x,w,z)
        for s in Z:add(x,B[i],s)
    initial=len(cols)
    for x,y in case['dummies']:
        for s in Z:add(x,y,s)
    D=4*(2*a-5)+(3*a-4)*(b-4); q,rem=divmod(D,3)
    assert len(case['dummies'])==q+bool(rem)
    assert rank(cols[:initial],P)==a*b*t-D
    assert rank(cols[:initial+3*q],P)==a*b*t-rem
    assert rank(cols,P)==a*b*t
    print('BASE_OK',a,b,P,D,q,rem,a*b*t)

if __name__=='__main__':
    path=Path(__file__).with_name('SEEDS.json')
    if not path.exists():path=Path(__file__).with_name('width3_certificates.json')
    cases=json.loads(path.read_text())
    assert len(cases)==6 and {(c['a'],c['b']) for c in cases}=={(a,b) for a in (4,5,6) for b in (4,5)}
    for case in cases:
        for P in (1009,1013):check(case,P)
