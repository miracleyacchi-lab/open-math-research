# Independent dispatcher and reverse-marked family audit (2027-01-01)
Sources fixed: dispatcher package /tmp/aop-marked-rank-dispatcher-DD3Es7-package, ZIP SHA256 3ca3e5a15d6140190208b89598396e0257347e37fbab1717d24bebaf55a74044, README SHA ca2b86948e6b68e800fabc206173cb5b0880374673cddc235d111e0174d19138. Reverse marked family /tmp/aop-koszul-reverse-marked-family-Me6JNg/PROOF.md SHA 9b67f4493e9887bf151b7627c8231b4c77fce5dd63d04d038ff8d48ce6bdd2ab. Result PASS mathematical label/reverse upper/physical finite rank and actual replay; literature statement lock separate peer audit. No Lean, no general AOP conclusion.
1. All 17 stored manifest members SHA256 check OK. Read-only replay using PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 python verify_records.py; python novel_witness.py, exit0. Did not create fresh filesystem directory (this agent's read-only environment), no outputs written or sources changed. Separately rebuilt complete raw integer-mark tangent matrix from JSON by NEW independent code, not source rank/projection routines.
Actual replay:
NEAR-V2 roots 96 (95 expected exact,1 defect exact), 487 records,4 modular replays.
REPRESENTATIVE-V2 roots26 (19 expected exact,7 defect exact),369 records,1 modular replay.
UNRESOLVED-ROOT (3,5,11,13;r74) [2144,2145],1256 records,0 modular replays.
Fixed raw marks S rank47 det858,J ranks182,427,move owner14 coordinate0 row[121,855], quotient610 det331,raw1080.
2. Independent actual full matrix: read explicit NOVEL-RAW-MARKS.json, check r47, core normalization/nonzero anchors, sole raw move old→new owner14, coord0,+1. Rows split-axis outermost then core lexicographic; each point columns all10 split replacements plus Σ(core dims−1)=13 core replacements times actual MOVED split mark. This is complete true affine tangent dimension23/block. Independent vectorized modular Gaussian elimination (below; no import of source physical.py) gave shape (1080,1081), rank1080, pivot-ordered FULL row minor determinant893 mod1009, omitted column only index1080, matrix SHA256 b1cb5ea4d594fb496e6864456c4748bf89320305ab33592385c515ad7e21fc39. Thus explicitly remove LAST ordinary point (index46), whose block includes omitted raw column; remaining 46*23=1058 columns subset of a nonzero full minor, independent. All-ranks closure for (3,4,9,10) valid over characteristic zero, independent of abstract rank2 family lemma. Direct integer axis-loss small arithmetic min [6,4,1,1], room−1; all axes mixed for r47 confirmed. No prior skew/positive families re-run.
3. Independent label/width/budget validator on ALL saved DAG states: dims positive, counts nonnegative, lengths exact, actual splits admissible, independently reconstructed inherited child counts and canonical children equal recorded, child N totals and raw column budget totals exactly parent. NEAR states487 split nodes211, visibility nodes2; REPRESENTATIVE369 split161 visibility1; UNRESOLVED1256 split496 visibility0. All physical visibility receipts' allocations valid, expected actual child ranks as recomputed. Formula dependencies remain mathematical earlier audited theorems CP0883/6/7; code uses exact same high-owner/independent-column/binary leaf conditions. Primary AOP source lock delegated peer. No inferred defect from short lower.
4. Common labelled split ranks: original i-aux inherited in both, opposite ordinary exact core radial mark becomes child i-aux; projection to each child effective tuple surjective, shared tuple irreducible ⇒ maximal actual rank opens both. Hence parent generic rank at least sum true child ranks, reverse upper U−sibling L valid. Full-owner elimination, width1 pure padding and quotient cap reuse earlier mathematical audit. Arithmetic candidate omissions only lower completeness. Physical fixed S is exact: rank d*rank(S)+raw quotient; donor off-axis movement of whole owner preserves S and yields block triangular extra map, rank gain computed exactly K→Q. Same-sign gain baseline valid. For gain≤2, if all matrices rank≤1 then any two different image lines require same row line by considering sum; a third independent row would force image proportional to both, contradiction. Therefore row-span and image-span both≥2 imply rank≥2 real coefficient family; finite1009 witness can lift to char0 via raw nonzero modular minor of a realized move. No higher rank inference.
5. Reverse marked family separate proof PASS. Odd square Koszul 3b×3b determinant nonzero by slices I, distinct diagonal D, cyclic P: commutator invertible. Pure map rank≤2, 2r=3b−1⇒secant proper. Terracini genuine parent's upper N−1. For b=2m+1,1≤j+l≤floor(m/2): peel j second-axis width2 siblings with precisely3 ordinary, old split-aux shared, sibling count r−3, binary exact full6b (m=n=3, widths3,b) raw6b+2. Residual aux increases3, ordinary decreases3 each. Third-axis peels put ALL existing B-aux in residual C side, share previous C-fibers, width2 sibling same exact formula full6w. Parent upper−actual sibling lower valid at each labelled split, giving final actual≤3wv−1. Raw surplus m−2(j+l)≥0 by adding true split budgets, so expected full. No general exact corank; b5 j1/l0 true lower44 separately certified. Guard recognizes only exact profile/permutations. Ran reverse_guard.py exit0, upper-only sanity (3,3,5;s4;0,3,0)44, (3,7,5;s7;0,0,3)104, (3,7,7;s7;0,3,3)146, (3,35,27;s31;0,9,21)2834, (3,101,51;s76;0,0,75)15452. Negative sanity rejected. 
6. UNRESOLVED (3,5,11,13;r74) is genuinely interval2144..2145. No actual physical visibility attempted in its recorded proof, so cannot infer defect or full. Actual highest axis child ranks494+1650, one rank-one transfer remains on this split. 
Independent raw direct replay core (run from package directory, read-only):
```python
import json, numpy as np, hashlib
from pathlib import Path
P=1009
z=json.loads(Path('NOVEL-RAW-MARKS.json').read_text())
d=z['dims']; r=z['rank']; core=d[:-1]; V=z['core_marks']; W=z['split_marks_after']
assert len(V)==len(W)==r==47
assert all([len(q) for q in v]==core and all(q[0]==1 for q in v) for v in V)
def outer(v):
    a=np.array([1],dtype=np.int64)
    for x in v: a=np.multiply.outer(a,np.asarray(x,dtype=np.int64)).reshape(-1)%P
    return a
cols=[]
for v,w in zip(V,W):
    c=outer(v)
    for j in range(10):
        q=np.zeros(10,dtype=np.int64); q[j]=1
        cols.append(np.multiply.outer(q,c).reshape(-1)%P)
    for i,dim in enumerate(core):
        for j in range(1,dim):
            q=np.zeros(dim,dtype=np.int64); q[j]=1
            a=outer(v[:i]+[q]+v[i+1:])
            cols.append(np.multiply.outer(w,a).reshape(-1)%P)
M=np.stack(cols,axis=1); A=M.copy(); pc=[]; det=1; k=0
for j in range(A.shape[1]):
    if k==A.shape[0]: break
    poss=np.flatnonzero(A[k:,j])
    if not len(poss): continue
    i=k+int(poss[0]); A[[k,i]]=A[[i,k]]
    t=int(A[k,j]); det=det*t%P
    A[k,j:]=A[k,j:]*pow(t,-1,P)%P
    A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j,None]*A[k,j:])%P
    pc.append(j); k+=1
assert (M.shape,k,det,set(range(M.shape[1]))-set(pc))==((1080,1081),1080,893,{1080})
assert hashlib.sha256(np.asarray(M,dtype='<i8',order='C').tobytes()).hexdigest()=='b1cb5ea4d594fb496e6864456c4748bf89320305ab33592385c515ad7e21fc39'
```
