import random, json
from itertools import product
from pathlib import Path
P=1009

def rank(A,p=P):
    A=[list(map(lambda x:x%p,row)) for row in A]; R=0
    for j in range(len(A[0]) if A else 0):
        i=next((i for i in range(R,len(A)) if A[i][j]),None)
        if i is None: continue
        A[R],A[i]=A[i],A[R]; f=pow(A[R][j],-1,p); A[R]=[(v*f)%p for v in A[R]]
        for i in range(R+1,len(A)):
            f=A[i][j]
            if f: A[i]=[(x-f*y)%p for x,y in zip(A[i],A[R])]
        R+=1
        if R==len(A):break
    return R

def cell(i,j):
    # nonnegative label marks; negative labels unmarked
    if i>=0 and j>=0:
        return [] if i==j else [(i*j,-i-j,1)]
    if i>=0 or j>=0:
        z=max(i,j);return [(-z,1,0),(-z*z,0,1)]
    return [(1,0,0),(0,1,0),(0,0,1)]

def matrix(rows,cols,pts):
    return [[y[ii]*z[jj]*v[k] for ii,i in enumerate(rows) for jj,j in enumerate(cols) for v in cell(i,j)] for y,z in pts for k in range(3)]

def cases():
    for t in (3,4,5):
        yield f'cross3x{t}',list(range(3)),list(range(3,3+t))
        yield f'strip{t}x3',list(range(t)),[-1,-2,-3]
        for u,v in product(range(3),repeat=2):
            yield f'residual{t}_{u}_{v}',list(range(t))+list(range(-1,-u-1,-1)),list(range(t))+list(range(-1,-v-1,-1))
    yield 'strip3x1',list(range(3)),[-1]

def main():
    rng=random.Random(20261207); results=[]
    for name,rows,cols in cases():
        D=sum(len(cell(i,j)) for i in rows for j in cols); E=(D+2)//3
        for trial in range(100):
            pts=[([rng.randrange(P) for _ in rows],[rng.randrange(P) for _ in cols]) for _ in range(E)]
            A=matrix(rows,cols,pts)
            if rank(A)==D and rank(A[:3*(D//3)])==3*(D//3):break
        else: print('FAIL',name,D,rank(A));continue
        assert all(rank(A[:3*e])==min(3*e,D) for e in range(1,E+1))
        results.append(dict(name=name,rows=rows,cols=cols,points=pts,D=D,trial=trial))
        print(name,D,E,'rank',rank(A),'trial',trial)
    Path(__file__).with_name('certificates.json').write_text(json.dumps(results,separators=(',',':'))+'\n')
    print('passed',len(results),'of',len(list(cases())))
if __name__=='__main__':main()
