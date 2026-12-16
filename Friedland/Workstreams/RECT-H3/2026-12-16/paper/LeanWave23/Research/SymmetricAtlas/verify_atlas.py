"""Dependency-free verifier for the exact modular prototype certificate."""
import hashlib, itertools, json, math
from pathlib import Path
p=Path(__file__).parent
w=json.loads((Path(__import__('sys').argv[1])).read_text())
P=w['p']; I,J=w['blocks']; A,B,C=w['local']; S=len(w['slots'])
assert all(u[key]==w['slots'][0][key] for u in w['slots'] for key in ('u','v','w','z'))
assert P>1 and all(P%d for d in range(2,math.isqrt(P)+1))
assert w['shape']==[A,I*B,J*C] and w['r']==I*J*S
a,b,c=w['shape']
assert 4<=a<=b<c<(a-1)*(b-1)
assert w['r']==(a*b*c+a+b+c-3)//(a+b+c-2)
M=[]
for i,j,k in itertools.product(range(A),range(B),range(C)):
    line=[0]*(S*(A+I*B+J*C))
    for s,u in enumerate(w['slots']):
        line[s*A+i]=u['b'][j]*u['c'][k]%P
        line[S*A+(s*B+j)*I+(u['u'][i]+u['w'][k])%I]=u['a'][i]*u['c'][k]%P
        line[S*(A+I*B)+(s*C+k)*J+(u['v'][i]+u['z'][j])%J]=u['a'][i]*u['b'][j]%P
    M.append(line)
raw=b''.join(x.to_bytes(8,'little') for r in M for x in r)
assert hashlib.sha256(raw).hexdigest()==w['matrix_sha256_le_i64']
piv=w['pivot_columns']
n=A*B*C
assert len(piv)==n and sorted(set(piv))==piv and piv[-1]<len(M[0])
T=[[r[j] for j in piv] for r in M]
det=1
for j in range(n):
    q=next(k for k in range(j,n) if T[k][j]%P)
    if q!=j:
        T[j],T[q]=T[q],T[j]
        det=-det
    entry=T[j][j]
    det=det*entry%P
    inv=pow(entry,-1,P)
    leader=T[j]
    for k in range(j+1,n):
        row=T[k]; v=row[j]*inv%P
        if v:
            for l in range(j+1,n):
                row[l]=(row[l]-v*leader[l])%P
        row[j]=0
assert det
print(f'shape={a,b,c}; rank target {w["r"]}; prototype={n}x{len(M[0])}; prime={P}; determinant={det}')
print(f'matrix SHA256={w["matrix_sha256_le_i64"]}')
