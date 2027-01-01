# Exact high-row marked rank for arbitrary-order Segre core by pure Hamming-neighbor scalar packing

A genuine arbitrary-order marked terminal rank evaluator for prescribed dimensions and a high row-owner count, with a combinatorial ordinary-owner placement gate. It uses full actual C-axis and A-axis auxiliary fibers ONLY; the other core axes have no auxiliary owners. Those core axes remain genuine separate Segre factors, never replaced by a vector factor for tangent directions or allowed mark choices. It generalizes the mechanism of CP0886 high-row construction (source PROOF SHA256 12cbd4bf3f3389eb0f208bc113b4029f0ea3a9243334bbbcd5661f1c7ea5fd8c), but the proof below is self-contained in actual linear algebra. Paper theorem, no Lean/AOP whole-domain claim.

## 1. Exact statement

Let physical vector format be (d,b_1,…,b_k,C), distinguished axes A (dim d≥1), Z (dim C≥1), with k≥1 separate intermediate Segre axes B_i of dimensions b_i≥2 (trivial axes may be ignored). Let W=⊗_{i=1}^k B_i, M=∏ b_i, L=Σ(b_i−1), and each actual pure core y∈W has true affine W-Segre tangent T_yW dimension L+1. Marked state has t ordinary full Segre tangent owners, u A-direction auxiliaries, w Z-direction auxiliaries, and ZERO auxiliaries along the intermediate B_i axes. Put row count m=t+w. Suppose
    m≥dM−L.
If m≥dM, true generic rank is full ambient dMC (no additional condition). Otherwise write
    r=dM−m ∈[1,L],   q=(C−t)_+,   h=min(d,r).
The claimed exact rank is
    dMC−r q+min(h u,r q)
under the following sufficient combinatorial placement condition.

Use coordinate core words in ∏_{i=1}^k {0,…,b_i−1}, Hamming distance counting unequal coordinates. There exists a FULL anchor word a, and r distinct residual words R, none equal to a, all at distance1 from a. Let
    K_R={word c : dist(c,s)≤1 for every s∈R}.
Give any word c capacity d−1 if c∈R and capacity d otherwise. Require
    t ≤ Σ_{c∈K_R} capacity(c).
In particular condition holds automatically whenever t≤d, since M≥L+1, choose any r neighbors of a, and a∈K_R, capacity d. Other practical sufficient conditions:
- r≤b_i−1 on one axis i and t≤d b_i−r: take R on one coordinate line through a, excluding a. Every word of that line lies in K_R, total line capacity d b_i−r.
- r=1 and t≤d(L+1)−1: K_R is the whole closed Hamming radius1 neighborhood of the sole residual word (L+1 words, exactly one residual). Choose any full neighboring anchor.
- r=2, with at least two nontrivial intermediate axes, t≤2d: choose two words at distance2 from each other, the two other corners of the resulting coordinate 2×2 rectangle are their common distance1 neighbors and one can be a; both have full capacity d.
No assumption t≤d is needed if another valid placement satisfies the general gate. Failure of gate makes no defect inference and does not assert lower rank; the generic upper below still holds in high count even if placement fails. The proof does not add fictitious B_i auxiliary arms or require all C-factor vectors independent beyond their generic span up to dimension C.

## 2. True generic upper and exact pre-Aux conormal

Actual ordinary full tangent at x_l⊗y_l⊗z_l has:
- true Z-direction whole row fiber x_l⊗y_l⊗Z;
- true A-direction radial A⊗y_l⊗z_l;
- true sum of INTERMEDIATE-axis arms x_l⊗T_{y_l}W⊗z_l, where T_{y_l}W is genuine tangent, NOT all W.
Every Z-aux owner supplies one such whole row fiber x_l⊗y_l⊗Z. For all m distinct row labels, their actual x_l⊗y_l are freely variable products of the factor vectors A and each B_i (ordinary z_l extra variable, Z-aux unused z). Generic span of m such products has rank min(m,dM), since pure tensors span all A⊗W, coordinate basis witness gives any m up to dimension. Hence conormal of these row constraints is Rrow⊗Z^* with Rrow actual annihilator of row products, dimension (dM−m)_+=r (if m≥dM no conormal and rank full).

For each ordinary l, let E_l=x_l⊗T_{y_l}W⊂A⊗W, dimension L+1. In quotient by E_l the ordinary l's own row projects zero. Conditional on the fixed actual x_l,y_l, all other m−1 genuine independent row product labels remain free. Their pure products span the full ambient and project to a spanning family of the quotient, dimension dM−(L+1). Because m−1≥dM−(L+1), generic projected row span is that whole quotient (successive pure-span witness). This finite collection of nonempty rank opens, one for each chosen ordinary l, intersects the row rank open on the SAME irreducible joint physical parameter product. Accordingly the sum of actual row space plus E_l is all A⊗W for every ordinary l on the common open.

If H(z) is a remaining row conormal, ordinary l's physical intermediate-arm constraints impose H(z_l) annihilate E_l. It already annihilates every row product on every z. Therefore H(z_l)=0, as true A⊗W dual matrix, even though intermediate tangent not full W. This also implies the required A-radial constraints at that ordinary label, so no additional no-Aux constraints remain. Conversely all row constraints and H(z_l)=0 certainly satisfy every ordinary tangent arm. Thus before A-aux the true generic conormal is exactly
    Rrow⊗(Z/Z_span)^*, Z_span=span{ordinary z_l}, dim r q.
Generic dim Z_span=min(t,C) by free actual z_l variables; no arbitrary Grassmannian genericity used. If q=0 rank full.

Finally an actual A-auxiliary at y⊗z (y must be pure product of each B_i) evaluates H(y,z) in A^*. This map has rank at most h=min(d,r) because coefficients lie in Rrow dimension r, and target dimension d. Thus final true generic conormal dimension is at least rq−min(h u,rq), proving claimed upper rank. These arguments remain valid before any coordinate placement hypotheses for the lower witness.

## 3. Actual coordinate row packing with genuine ordinary centers

Assume r>0 and choose R,a satisfying placement gate. There are M coordinate basis words of W, each an actual pure tensor. Place d physical row owners at each full word c∉R and d−1 at each residual c∈R. Exactly dM−r=m true row-owner labels used. Fill the t ordinary labels into the permitted center words K_R within stated capacities; the other m−t=w are the original Z-aux labels. All row owners at any assigned word have their actual intermediate factor coordinates fixed to that coordinate word. Ordinary labels can use a residual row if its d−1 capacity allows, and may have the same physical y-center but distinct x,z; no requirement that pure core labels already generic at a rank lower witness.

Choose their genuine x_l vectors to have every d distinct vectors independent. At each full row the d independent row constraints kill all dual coefficients in that row for every z. At each residual row s the d−1 independent vectors leave a single annihilator line ℓ_s⊂A^*. The ℓ_s for residual rows can be chosen in general linear position (any≤d distinct independent), because the sets of row-owner vectors in the different rows are disjoint free sets: for each fixed collection of ≤d residual rows, choose independent target dual lines and assign d−1 vectors spanning each chosen line's hyperplane annihilator. Nonzero minor open for their lines, intersect with full every-d-vector open. This argument also works at d=1 (no labels in residual rows, only singleton line independence required). No actual x_l duplicate is inserted.

Now at each ordinary l with center c∈K_R and actual z_l, every residual s has dist(c,s)≤1. If s≠c, it is a genuine one-axis neighbor of the ordinary center, so its coordinate pure vector e_s lies in actual T_{e_c}W by varying precisely that intermediate factor. Ordinary constraint H(z_l)(x_l,e_s)=0 eliminates the remaining scalar at row s, since x_l is outside the row's d−1 split-vector set and every d distinct independent. If s=c is itself residual, its own FULL ordinary A-direction radial A⊗e_c⊗z_l eliminates that scalar (even though x_l was among the row constraints). Full rows already zero. Hence all actual ordinary z_l occupied slices vanish throughout the remaining conormal. Specialize these t z_l to span first min(t,C) basis directions; if t≤C, distinct basis vectors, if t>C the extras may repeat. Rank witness only; free generic labels not restricted. Conversely vanishing there with all row constraints satisfies every actual ordinary arm. Therefore physical remaining conormal is precisely r scalar-line rows
    H_s(z')=ℓ_s f_s(z'),   z' in a fixed free quotient Z' of dim q,
with independent scalar forms f_s. So base rank agrees with generic upper formula. If q=0, complete.

## 4. Crucial genuine pure mark for ANY mixed-axis residual subset

Need isolate an arbitrary block I⊂R of h or fewer residual rows, possibly associated to different intermediate axes. Unlike CP0886 single-vector B case, cannot take an arbitrary sum of basis words as an actual B'-product label. Instead use the FULL anchor word a. Every residual word differs from a at exactly one coordinate. For each axis j let S_j be the set of coordinate labels α≠a_j for which the corresponding neighbor word (a_1,…,α,…,a_k) lies in I. Form one TRUE pure intermediate-core vector
    y_I = ⊗_{j=1}^k (e_{a_j}+Σ_{α∈S_j} e_α).
Its expansion contains the anchor (a full row), exactly the selected I among all distance1 neighbors with coefficient1, and possibly terms differing from a in at least two coordinates. Those multi-axis terms are ALL full rows, since residual R consists only of distance1 neighbors. Therefore, on actual remaining conormal whose full rows are identically zero, evaluation at this pure y_I is EXACTLY Σ_{s∈I} ℓ_s f_s. No grouped B' vector freedom assumed, no false additivity of pure tensors; the higher terms vanish because actual row constraints already killed them. For I singleton this also works, and for I empty mark irrelevant.

Take cyclic list of the r residual indices repeated q times; partition consecutive entries into blocks of h except possible last shorter. Every block contains distinct indices (h≤r). Choose one actual A-aux mark per block with above y_I and z' a Vandermonde vector (1,λ,…,λ^{q−1}) in the free Z' directions, λ distinct across all blocks. The ℓ_s for each block are independently positioned (|I|≤d) so evaluation zero in A^* is exactly |I| separate scalar constraints f_s(z')=0. Each row index occurs q times in DIFFERENT blocks; Vandermonde evaluations at distinct λ give independent conditions on its scalar q-dimensional form space. Thus every prefix of this single actual ordered mark list contributes exactly min(h u,rq) independent conditions after u marks. If u exceeds total blocks append arbitrary genuine marks, no effect once zero. As C=1 or q=0 case is already resolved no Vandermonde needed. This proves actual rank lower with physical owner variables; nonzero minors at the specialization give generic lower, completing exact formula. Matrices from this witness are actual full tangent columns and actual A/Z auxiliary fibers. In particular the extension to arbitrary-order core does not relax their pure nature.

## 5. Independent replay examples

The following Python 3 GF1009 replay constructs two new actual marked matrices of vector dimensions (2,2,3,5). The first has t=2,u=1,w=7, r=3,q=3,h=2, formula rank 60−9+2=53. Its first actual A-aux selects two residual neighbors on DIFFERENT intermediate axes, so exercises crucial §4 support. The second has t=3>d=2,u=1,w=8,r=1,q=2,h=1, formula rank59. It assigns one actual ordinary to the residual center, exercising its needed genuine A radial, proving the placement gate goes beyond t≤d. Raw duplicate tangent radials deliberately retained. These modular ranks also lift lower minors to char0, but the general proof is symbolic above; no claim a finite witness alone proves all counts.

```python
#!/usr/bin/env python3
# Independent exact GF1009 actual coordinate witnesses for high-order high-row terminal formula.
# Raw tangent columns keep duplicate radials. Uses only actual products, no arbitrary grouped vectors.
from itertools import product
from hashlib import sha256
p=1009
def basis(n,i):
 return [int(j==i) for j in range(n)]
def rank_mod(mat):
 A=[r[:] for r in mat]
 r=0
 pivots=[]
 for j in range(len(A[0])):
  i=next((i for i in range(r,len(A)) if A[i][j]%p),None)
  if i is None: continue
  A[r],A[i]=A[i],A[r]
  a=pow(A[r][j],-1,p)
  A[r]=[a*x%p for x in A[r]]
  for i in range(r+1,len(A)):
   a=A[i][j]
   if a: A[i]=[(x-a*y)%p for x,y in zip(A[i],A[r])]
  pivots.append(j)
  r+=1
 return r,pivots
def witness(d,b,C,residual,ordinary_per_word,u):
 dims=(d,*b,C)
 M=1
 for a in b: M*=a
 anchor=(0,)*len(b)
 assert anchor not in residual
 assert all(sum(x!=0 for x in r)==1 for r in residual)
 words=list(product(*[range(a) for a in b]))
 r=len(residual)
 t=sum(ordinary_per_word.values())
 assert all(sum(x!=y for x,y in zip(c,s))<=1 for c in ordinary_per_word for s in residual)
 q=max(C-t,0)
 h=min(d,r)
 marks=[]
 aindex=0
 zindex=0
 for word in words:
  num=d-int(word in residual)
  nt=ordinary_per_word.get(word,0)
  assert nt<=num
  for k in range(num):
   aindex+=1
   kind=-1 if k<nt else len(dims)-1
   if kind==-1:
    z=basis(C,zindex%C); zindex+=1
   else: z=basis(C,0)
   marks.append((kind, [[1,aindex]]+[basis(n,i) for n,i in zip(b,word)]+[z]))
 assert zindex==t
 assert aindex==d*M-r
 # This replay uses d=2, so residual single-vector row annihilators automatically general.
 assert d==2
 seq=list(residual)*q
 blocks=[seq[k:k+h] for k in range(0,len(seq),h)] if h else []
 for k in range(u):
  block=blocks[k] if k<len(blocks) else []
  y=[basis(n,0) for n in b]
  for word in block:
   a=next(i for i,z in enumerate(word) if z)
   y[a][word[a]]=1
  z=[0]*min(t,C)+[pow(k+2,j,p) for j in range(q)]
  if not any(z): z=basis(C,0)
  marks.append((0,[basis(d,0)]+y+[z]))
 multi=list(product(*[range(a) for a in dims]))
 cols=[]
 for kind,mark in marks:
  for i in (range(len(dims)) if kind<0 else [kind]):
   for k in range(dims[i]):
    vec=mark[:];vec[i]=basis(dims[i],k)
    col=[]
    for word in multi:
     a=1
     for j,s in enumerate(word): a=a*vec[j][s]%p
     col.append(a)
    cols.append(col)
 mat=[list(row) for row in zip(*cols)]
 R,pivots=rank_mod(mat)
 expect=d*M*C-r*q+min(h*u,r*q)
 assert R==expect
 digest=sha256(('\n'.join(' '.join(map(str,row)) for row in mat)+'\n').encode()).hexdigest()
 print('format',dims,'ordinary',t,'Aaux',u,'Caux',d*M-r-t,'residual',residual)
 print('matrix',len(mat),len(cols),'gf1009_rank',R,'sha256',digest)
 print('actual A-aux marks',[mark for kind,mark in marks if kind==0])
 print('pivots',pivots)
witness(2,(2,3),5,[(1,0),(0,1),(0,2)],{(0,0):2},1)
witness(2,(2,3),5,[(0,1)],{(0,0):2,(0,1):1},1)
print('PASS')
```

Actual exact Python stdin replay exited 0:
```text
format (2, 2, 3, 5) ordinary 2 Aaux 1 Caux 7 residual [(1, 0), (0, 1), (0, 2)]
matrix 60 61 gf1009_rank 53 sha256 c867c094e0695d6082ba3c6cfca8da5a83f58838f7f75233ee5338ffb7bb1baf
actual A-aux marks [[[1, 0], [1, 1], [1, 1, 0], [0, 0, 1, 2, 4]]]
pivots [0, 1, 3, 5, 6, 8, 9, 10, 11, 12, 15, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]
format (2, 2, 3, 5) ordinary 3 Aaux 1 Caux 8 residual [(0, 1)]
matrix 60 78 gf1009_rank 59 sha256 b298135baa040933f84c396aadfaace4495253cf93321c6461831108fd52d093
actual A-aux marks [[[1, 0], [1, 0], [1, 1, 0], [0, 0, 0, 1, 2]]]
pivots [0, 1, 3, 5, 6, 8, 9, 10, 11, 12, 15, 17, 18, 21, 22, 23, 24, 25, 27, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
PASS
```

## Scope

The upper formula uses the correct high threshold m≥dM−L, not the grouped-matrix high threshold (d−1)M. Since L can be much smaller than M−1 when many factors, this is stricter and is explicitly retained. For r>0 the lower requires actual Hamming placement above (t≤d sufficient, broader alternatives). For k=1 it is strict high CP0886 (m≥(d−1)B+1), not its separate equality result. Other auxiliary directions absent. Every rank here is generic actual marked affine span, not automatically expected or all-ordinary. This supplies an actual terminal evaluator in arbitrary product order and prescribed dimensions when the gate holds; outside it a new proof is required. No unverified external computation used for theorem.
