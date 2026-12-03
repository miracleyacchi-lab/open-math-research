import json, math, random
from pathlib import Path
from search_base import rows,rank
ROOT=Path(__file__).parent
SEEDS=json.loads((ROOT/'seeds.json').read_text())

def det_bareiss(A):
    A=[list(map(int,x)) for x in A];n=len(A);sg=1;prev=1
    for k in range(n-1):
        i=next((i for i in range(k,n) if A[i][k]),None)
        if i is None:return 0
        if i!=k:A[k],A[i]=A[i],A[k];sg=-sg
        v=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                x=A[i][j]*v-A[i][k]*A[k][j];assert x%prev==0;A[i][j]=x//prev
            A[i][k]=0
        prev=v
    return sg*A[-1][-1]

def inverse(A,p):
    n=len(A);B=[[x%p for x in row]+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        i=next(i for i in range(j,n) if B[i][j]);B[j],B[i]=B[i],B[j];z=pow(B[j][j],-1,p);B[j]=[x*z%p for x in B[j]]
        for i in range(n):
            if i==j:continue
            z=B[i][j];B[i]=[(x-z*y)%p for x,y in zip(B[i],B[j])]
    X=[row[n:] for row in B]
    assert all(sum(A[i][l]*X[l][j] for l in range(n))%p==int(i==j) for i in range(n) for j in range(n))
    return X

def core(seed):
    m,n=seed['m'],seed['n']; d=m+n;w=(d-1)//2;ps=[tuple(tuple(x) for x in p) for p in seed['pairs']]
    assert len(set(x for pair in ps for x in pair))==2*d
    groups=[ps[:w],ps[w:2*w]];shared=ps[-1]
    coeff=[(v['B'],v['E']) for v in seed['coeff']]
    return m,n,groups,shared,coeff

def check(m,n,groups,shared,coeff,p=1009):
    d=m+n; assert len(groups[0])==len(groups[1])==(d-1)//2
    ps=groups[0]+groups[1]+[shared];assert len(set(x for pair in ps for x in pair))==2*d
    assert all(i!=k and j!=l for (i,j),(k,l) in ps)
    assert all(0<=i<m and 0<=j<n for pair in ps for i,j in pair)
    for s,(B,E) in enumerate(coeff):
        M=rows(m,n,groups[s]+[shared],B,E);assert not any(M[d-1+1-s]);A=M[:d-1]+[M[d-1+s]]
        assert rank(A,p)==d,(m,n,s)
    return True

def extend(m,n,groups,shared,coeff,axis):
    # Add two rows or columns. Both private pairs use opposite diagonals of new 2x2 square.
    if axis==0:
        a,b=m,n;m+=2
        for s,(B,E) in enumerate(coeff):
            B.extend([[0]*n for _ in range(2)]);E.extend([[0]*n for _ in range(2)])
            pair=((a,s),(a+1,1-s));groups[s].append(pair)
            # B differences zero, E cross evaluation on each new row variable =1.
            E[a+1][1-s]=1;E[a][1-s]=0;E[a][s]=1;E[a+1][s]=0
    else:
        a,b=m,n;n+=2
        for s,(B,E) in enumerate(coeff):
            for row in B+E:row.extend([0,0])
            pair=((s,b),(1-s,b+1));groups[s].append(pair)
            # E differences zero, B cross evaluation on each new col variable =1.
            B[s][b]=1;B[s][b+1]=0;B[1-s][b+1]=1;B[1-s][b]=0
    return m,n,groups,shared,coeff

def construct(m,n):
    # Odd first dimension, even second dimension. Swap dimensions if needed at proof level.
    assert m%2 and not n%2 and m>=3 and n>=4 and m*n>=2*(m+n)
    seed=SEEDS[0 if n>=6 else 1]
    out=core(json.loads(json.dumps(seed)))
    while out[0]<m:out=extend(*out,0)
    while out[1]<n:out=extend(*out,1)
    assert out[:2]==(m,n)
    return out

def write_lean(mats):
    def matrix(A):return '!!['+';\n  '.join(', '.join(str(x%1009) for x in row) for row in A)+']'
    code='''import Mathlib\n\nnamespace ResearchVerification\n\n/-- Exact bin budget for an odd normal dimension, with one leftover label. -/\ntheorem crossCarryOddBudget (d t k : ℤ)\n    (hd : 0 ≤ d) (h : (2*t+1)*(2*d+1) ≤ 2*k) :\n    t*(2*d+1)+d+1 ≤ k := by\n  have he : (2*t+1)*(2*d+1) = 2*(t*(2*d+1)+d)+1 := by ring\n  rw [he] at h\n  omega\n\n'''
    for j,A in enumerate(mats):
        X=inverse(A,1009);name=f'crossCarryCore{j+1}'
        code+=f'def {name} : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=\n  {matrix(A)}\n\ndef {name}Inv : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=\n  {matrix(X)}\n\ntheorem {name}RightInverse : {name} * {name}Inv = 1 := by\n  ext i j\n  fin_cases i <;> fin_cases j <;> decide\n\n'
    code+='end ResearchVerification\n\n#print axioms ResearchVerification.crossCarryOddBudget\n'+''.join(f'#print axioms ResearchVerification.crossCarryCore{j+1}RightInverse\n' for j in range(len(mats)))
    (ROOT/'ResearchVerification/Friedland/CrossCarry.lean').write_text(code)

def main():
    mats=[]
    for seed in SEEDS:
        m,n,groups,shared,coeff=core(seed);check(m,n,groups,shared,coeff)
        for s,(B,E) in enumerate(coeff):
            M=rows(m,n,groups[s]+[shared],B,E);A=M[:m+n-1]+[M[m+n-1+s]];det=det_bareiss(A);assert det%1009!=0;inverse(A,1009);mats.append(A)
            print('CORE',m,n,s,'integer determinant',det,'mod1009',det%1009,flush=True)
    write_lean(mats)
    count=0
    for m in range(3,24,2):
        for n in range(4,25,2):
            if m*n<2*(m+n):continue
            obj=construct(m,n);check(*obj);count+=1
    print('ODD_EXTENSION_CHECKS',count,flush=True)
    count=0
    for a in range(5,35):
        for b in range(a,55):
            for d in range(2,a+b-3):
                l=(d+1)//2;R=(a-1)*(b-1)
                assert l<=((a-1)//2)*((b-1)//2) and 4*l<=R
                if d%2 and d>=9:
                    # reduced m',n' with total d, at least 3, odd/even after axis swap
                    candidates=[(u,d-u) for u in range(3,a-1) if 3<=d-u<=b-2 and u*(d-u)>=2*d]
                    assert candidates,(a,b,d)
                count+=1
    print('TILE_AND_REDUCED_DIMENSION_CHECKS',count,flush=True)
if __name__=='__main__':main()
