# r98 original S4 candidate independent arithmetic audit (PASS, not Lean)

Input `h3-dot-fa-lead/r98-s4-extractor-source2039-v1/r98_s4_candidate.json` 1,331,452 bytes, SHA256 6192dbf07316b167440313bbfb4b714e421f625ae2b73a66ce5d6c96320d777f. Parent-produced fixed seed1 certificate candidate, exact generated C++ SHA56d7d9a9cd0796c2c8e350307b25f6a441abec520e380df193ed1c944fcbd48d, original pinned s4.cpp SHA daf73bab8161eefc69d76ebf025ea507fd848a3a080ef0c9986c14b6c08b21a6. No edits, no Gaussian elimination or rank computation. NumPy int64 arithmetic only, all entries reduced modulo1009. Every original RNG factor/velocity and literal projected product checked, both sides of all supplied square inverses verified; exact historical J entries recomputed from supplied field factors and original formula, not rank searched. Actual Lean kernel still unproved.

Exact command executed from workspace root:

```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 - <<'PY'
import json,hashlib,numpy as np
from pathlib import Path
p=Path('h3-dot-fa-lead/r98-s4-extractor-source2039-v1/r98_s4_candidate.json')
raw=p.read_bytes(); sha=hashlib.sha256(raw).hexdigest(); assert sha=='6192dbf07316b167440313bbfb4b714e421f625ae2b73a66ce5d6c96320d777f'
o=json.loads(raw); P=1009; a,b,c,r,E,seed=o['params']; assert (a,b,c,r,E,seed)==(13,13,33,98,71,1)
def A(x):return np.asarray(x,dtype=np.int64)
def check(x,y,label):
 if not np.array_equal(A(x),A(y)): raise AssertionError(label)
def product(x,y):return (A(x)@A(y))%P
def eye(n):return np.eye(n,dtype=np.int64)
def inv(x,y,key):
 assert A(x).shape==A(y).shape==(len(x),len(x)),key
 check(product(x,y),eye(len(x)),key+' right')
 check(product(y,x),eye(len(x)),key+' left')
def split(piv,free,n,key):
 assert sorted(piv+free)==list(range(n)) and len(set(piv+free))==n,key
state=seed
def rnd(n):
 global state
 v=[]
 for j in range(n):
  state=(1664525*state+1013904223)&0xffffffff
  v.append(1+(state//16)%1008)
 return v
Y=A([rnd(b) for _ in range(r)]); Z=A([rnd(c) for _ in range(r)]); vel=A([rnd(a) for _ in range(r)])
for x,k in [(Y,'Y'),(Z,'Z'),(vel,'vel')]:check(x,o[k],'original RNG '+k)
M=[(i+1)*r//a-i*r//a for i in range(a)]; K=[b-m for m in M]; ids=[list(range(i*r//a,(i+1)*r//a)) for i in range(a)]
elf=[c-M[g]-M[(g-1)%a] for g in range(a)]
xs=[K[g]*elf[g]-(r-M[g]-M[(g-1)%a]) for g in range(a)]
d=[M[i]-K[(i+1)%a] for i in range(a)]
for x,k in [(M,'M'),(K,'K'),(ids,'ids'),(elf,'ell'),(xs,'X'),(d,'d')]:
 assert x==o[k],k
assert all(x>0 for x in xs) and sum(xs)==195 and sum(m*d0 for m,d0 in zip(M,d))==204
yp=[];zp=[];W=[A(w) for w in o['Wtranspose']]; Us=[A(w) for w in o['U']]
ops=0
for g in range(a):
 i=(g-1)%a; PP=A(o['P'][g]); QQ=A(o['Q'][g]); yy=Y[ids[g]].T; zz=Z[ids[g]+ids[i]].T
 assert PP.shape==(K[g],b) and QQ.shape==(elf[g],c)
 for R0, C0, piv,free,IV,k0 in [
   (PP,yy,o['pivotY'][g],o['freeY'][g],o['invY'][g],'Y'),
   (QQ,zz,o['pivotZ'][g],o['freeZ'][g],o['invZ'][g],'Z')]:
  split(piv,free,C0.shape[0],k0)
  check(product(R0,C0),np.zeros((R0.shape[0],C0.shape[1]),dtype=np.int64),k0+' ann')
  check(R0[:,free],eye(len(free)),k0+' free')
  inv(C0[piv,:],IV,k0+' pivot')
  ops+=4
 py=product(Y,PP.T); pz=product(Z,QQ.T)
 check(py,o['projY'][g],'projY');check(pz,o['projZ'][g],'projZ')
 yp.append(py);zp.append(pz);ops+=2
 FF=py[ids[i]].T;check(FF,o['F'][i],'F real')
 pf=o['pivotF'][i];ff=o['freeF'][i];split(pf,ff,M[i],'F')
 inv(FF[:,pf],o['invF'][i],'F pivot');check(product(FF,W[i].T),np.zeros((K[g],d[i]),dtype=np.int64),'F W');check(W[i][:,ff],eye(d[i]),'W free')
 ap=ids[g]+[ids[i][j] for j in pf]; af=[ids[i][j] for j in ff]
 assert ap==o['combinedPivotLabels'][i] and af==o['combinedFreeLabels'][i]
 inv(Y[ap].T,o['invCombinedY'][i],'combinedY');ops+=6
 outside=[j for k in range(a) if k not in (i,g) for j in ids[k]]
 assert outside==o['outside'][g]
 O=np.outer(py[outside[0]],pz[outside[0]]) # shape only; exact vectorized outer all columns:
 OT=(py[outside,:,None]*pz[outside,None,:]).reshape(len(outside),K[g]*elf[g])%P
 check(OT,o['Otranspose'][g],'O real'); po=o['pivotO'][g];fo=o['freeO'][g];split(po,fo,OT.shape[1],'O')
 check(product(Us[g],OT.T),np.zeros((xs[g],len(outside)),dtype=np.int64),'U O')
 check(Us[g][:,fo],eye(xs[g]),'U free');inv(OT.T[po,:],o['invO'][g],'O pivot');ops+=5
cols=[]
for i in range(a):
 f=(i+1)%a
 for u,t in enumerate(ids[i]):
  for wv in W[i]:
   column=[]
   for g in range(a):
    if g in (i,f):
     column.extend([0]*xs[g]);continue
    y=np.zeros(K[g],dtype=np.int64)
    for j,s in enumerate(ids[i]):
     if u==j:continue
     k=(int(wv[j])*(int(vel[s,g])-int(vel[t,g]))*pow((j-u)%P,-1,P))%P
     y=(y+k*yp[g][s])%P
    z=np.outer(y,zp[g][t]).reshape(-1)%P
    column.extend((Us[g]@z%P).tolist())
   cols.append(column)
JJ=A(cols);check(JJ,o['Jtranspose'],'literal original J field product')
sel=o['selectedJColumns'];assert len(sel)==len(set(sel))==195 and all(0<=i<204 for i in sel)
inv(JJ.T[:,sel],o['invJ'],'final J inverse')
print('R98 exact independent literal arithmetic PASS',sha)
print('RNG arrays Y98x13 Z98x33 vel98x13; all 13 P/Q/F/O ann/free/pivot, combined Y; literal original Jtranspose',JJ.shape,'and selected J inverse 195x195')
print('No rank calculation; exact product/read checks',ops+3,'(forward and reverse inverse products)')
PY
```

Observed command exit0, tool wall 0.356445247s. Exact output:
```
R98 exact independent literal arithmetic PASS 6192dbf07316b167440313bbfb4b714e421f625ae2b73a66ce5d6c96320d777f
RNG arrays Y98x13 Z98x33 vel98x13; all 13 P/Q/F/O ann/free/pivot, combined Y; literal original Jtranspose (204, 195) and selected J inverse 195x195
No rank calculation; exact product/read checks 276 (forward and reverse inverse products)
```
The printed 276 is the audit's aggregate operation counter, not an exact count of mathematical assertions. All `assert` checks succeeded. No rank computed, no search. Actual Lean verifier still required.

## Exact W13×13 high not-yet-paid lookup
Only 3 keys checked in frozen records. Endpoint r112 c47 E57, r119 c57 E50, r126 c70 E43. Hard ledger hard_true_numeric (not exclusion), Bank/Flow unresolved, no direct809/DP/QR596 paid. r112 in Direct1146/1189 r5.csv as pass1 seed1 and Direct1189 remaining673.csv; Q3R4 dispatch R5_remaining673 index1. r119/r126 Q3R4 dispatch th718 only indices6/10, paper theorem 7.18. r119 d26>L (P.3 third group), r126 d19≤L (7.9(i) Appendix N). No exact original GridSpan source found under authorized restored source trees. FA-Q3R4-high-dispatch.json SHA52f6840086271b659346df6e10f80d67ae4e3a6b64e1a07c45bf9c8d2c853dba. These are unproved actual rows; paper classification not a Lean acceptance.
