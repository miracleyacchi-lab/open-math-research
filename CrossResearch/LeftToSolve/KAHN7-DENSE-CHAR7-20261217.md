# Kahn: arbitrary-order sparse-row reduction and seven-form dense-row theorem in characteristic 7
Research checkpoint 2026-12-17 11:00 JST. This is a new partial result and a finite exact linear-algebra proof certificate over arbitrary characteristic-seven fields, NOT a general solution, NOT Lean-checked.

## 1. Statement and prior work
Let R_m=F[x_1,...,x_m]/(x_i^3). For a field F, seek nonzero product of arbitrary independent linear forms. This is the polynomial statement of [official step R2.H2](https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2) when F is algebraically closed and the specified column support condition holds. The official R2 file was freshly fetched at blob 609a14c66abd93a759a1703c580de0a840e7cfc3; the exact H2 quantifies F, finite E,J and independent A:E→J→F with every nonzero column support>=4. The R2 proof uses the existing elimination of columns supported on at most three rows to reach H2. R2.H1 bridges polynomial nonvanishing and permanent selection. No changes to official reductions.
Use previous [six-form theorem](KAHN6-ALL-FIELDS-20261217.md), blob 2f5864fee45a75c3c05cdf12cdad45efbc2adcf4, which proves unconditional nonvanishing through six forms on paper. Its proof chain was read and the exact field-general kernel/pair argument reviewed; not formalized. This turn proves:
(A) If the theorem is true for all n-1 independent forms over an algebraic closure, a minimal n-form counterexample has no row of support 1 or 2, in addition to the existing sparse-column exclusion.
(B) Over every characteristic-seven field, seven independent forms in seven variables, one of which is fully supported, have nonzero product. This also applies in larger ambient dimension whenever some invertible seven-column minor has a fully supported row.
(C) With the previous known Boolean inclusion lemma, the seven-form dense-row case holds in characteristic zero, >=11, 2,3 as well. The dense-row characteristic-five case and no-dense-row cases (except characteristics 2,3) have not been solved.
The result B combines a field-general coefficient argument with a complete finite enumeration of support graphs and rank certificates in the prime field. This is not merely sampling matrices over F7.

## 2. General sparse-row elimination
Work over an algebraic closure in characteristic !=2,3 (the omitted characteristics are already covered by Frobenius). If a row is proportional to x, taking the coefficient of x in the vanishing product contradicts the n-1 theorem on the other forms restricted to x=0: their restrictions are independent because x belongs to the original independent list.
For a support-two row rescale its two variables to make it x+y, and write Q=product(other n-1 forms). Assume (x+y)Q=0 in the cube quotient; use the multigrading by total degree in x,y with other variables as coefficient ring. The x,y-degree-zero and degree-one components of Q vanish: multiplication x+y is injective from those degrees (the images of x,y at degree two are independent even over any coefficient ring). Its degree-two component is necessarily C(x^2-xy+y^2), since the coefficient equations in degree three are A+B=0 and B+D=0 for A x²+B xy+D y². Thus for any scalar t, the valid cube-algebra homomorphism y→tx sends Q to C(1-t+t²)x² (higher x,y degrees die).
The quadratic has two distinct roots t_1,t_2 over the algebraic closure (discriminant -3). At either root Q specializes to zero. The restricted n-1 linear forms cannot remain independent, by the n-1 theorem in the ambient m-1 variables. The kernel of the linear specialization is exactly span(y-tx); therefore both y-t_1 x and y-t_2 x must belong to the span of the original n-1 forms in Q. Their span contains x+y, contradiction to independence. This proves (A). Scalar extension preserves linear independence and coefficientwise vanishing, so this is a valid reduction in all fields when the previous order is proved over extensions. It is a general row elimination, distinct from the official sparse-column elimination. Historical priority not established.

## 3. Characteristic-seven pair theorem
In R_7 over any field of characteristic seven let L=sum x_i and M=sum a_i x_i, independent. Then
    L^6 M^6=0  iff  max multiplicity of the ratios a_i is at least 5.
Proof: all linear forms T satisfy T^7=0. Hence replacing M by M-aL leaves L^6M^6 unchanged. If at least five ratios equal, the replaced M has support <=2, so its sixth power vanishes (total capacity <=4).
Conversely suppose max multiplicity <=4. If at least four distinct values occur, use the bounded multinomial expansion. For e_i<=2 and sum e_i=12, the coefficient in L^6 M^6 equals the nonzero scalar (6!)²/product(e_i!) times [z^6] product_i(1+a_i z)^{e_i}. The deficits 2-e_i sum to 2. Let P_D be the product over the 14 labelled occurrences of ratios (two copies each) outside a subset D. Supposed vanishing gives [z^6]P_D=0 for every size-two D. Define C(D)=[z^(8-|D|)]P_D. For distinct values a,b on labels j,k of D,
    C(D minus j)-C(D minus k)=(a-b)C(D).
Choose eight labels consisting of two copies each of four distinct ratios. Every subset of these labels of size >=3 has two distinct values; induction from size 2 yields C(D)=0 at each size <=8, contradicting C(D)=constant coefficient 1 at size 8.
If there are only two or three distinct ratios, change basis of span(L,M) by GL2. The product L^6 M^6 transforms by a nonzero scalar: elementary additions preserve it since L^7=M^7=0, diagonal scaling and swap also preserve up to a unit; these operations generate GL2. For two groups choose basis so the forms have disjoint supports. For three groups choose the first form zero on one group and the second on another; both are nonzero on third, and scale the two forms and the variables to write them A+C and B+C, where A,B,C are sums of variables on disjoint groups. The two-group case is the same with C empty. Each group of size m can take any power up to min(6,2m) nonzero in its cube algebra (choose bounded exponents, factorials invertible). The sum of these caps is at least 12, since the sizes sum to 7 and max<=4, so clipping at 6 loses at most 2 from 14. Choose i,j,k within caps summing to 12; then i,j<=6 and k=12-i-j. The multidegree (i,j,k) component of (A+C)^6(B+C)^6 is binom(6,i)binom(6,j) A^i B^j C^k, nonzero by disjoint variables and char7. This proves the equivalence for all fields, including algebraic closures. Exact independent regression on every normalized F7 ratio tuple (0,1,a,b,c,d,e) corroborates it but is not used as extrapolation.

## 4. Reduce the dense-row case to sparse support graphs
Suppose a vanishing product of seven independent forms in R7, char7, one dense row rescaled to L=sum x_i and Q=product(M_i), i=1..6. By six-form theorem Q!=0. Multiplication L from degree6 to7 has kernel span(L^6). This follows from the Boolean inclusion matrix theorem in KAHN5 (p=n), or independently from the exact 393-by-357 matrix of monomials, rank 356 mod7, checked in the certificate; rank remains 356 over every extension. Since L^7=0 and L^6!=0, Q=c L^6, c!=0. Each M_i divides Q, so multiplying by M_i^6 gives L^6 M_i^6=0. Section 3 implies
    M_i=a_i L+u_i,  1<=|supp(u_i)|<=2.
The forms L,u_1,...,u_6 are independent, obtained by row subtraction. Define G on seven vertices, one edge for each u_i, with singleton support represented by loop and double edges permitted. For each connected component, its edge count is at most its vertex count by independence of the corresponding row forms. Connectivity gives at least v-1 edges (with v=1 allowed). Total edges =6 and vertices=7, so exactly one tree component, all others unicyclic (a single cycle can be a loop or a double edge). This includes isolated vertices as trees of size one. Relabeling vertices and permuting rows preserves all hypotheses. The finite canonical enumeration in the certificate generates every tree by induction adding a leaf and every connected unicyclic multigraph by adding an edge or loop to a spanning tree. Canonicalization takes the lexicographically least sorted edge list among permutations within degree classes, and orders those classes by degree. Thus it identifies exactly the isomorphism types. For disjoint union it enumerates one tree and a multiset of the other components with total seven vertices. It generates 234 types (tree counts 1,1,1,2,3,6,11 for sizes 1..7; unicyclic counts 1,2,4,9,20,49 for sizes 1..6).
Write P=product(u_i). Every partition into two pairs and one triple defines a homomorphism R7→R3: map pair variables to y,-y, and triple variables to z,tz,(-1-t)z; t in prime field F7. These maps kill L and hence send P=Q mod L to zero. This gives 35*3*7=735 exact linear equations on the bounded monomial coefficients of P: the only relevant output coefficient is y1²y2²y3² (degree6 top), and each input monomial's multiplier is the product of its coordinate weights if and only if each group's exponent sum is 2, else zero. Let E be the bounded exponents obtained by choosing one endpoint of each edge; C(e) counts such choices. If C(e)=1 its coefficient in P is a product of six nonzero edge-end coefficients, so nonzero over every field.
The following certificates are over F7 but apply algebraically to arbitrary char7 fields: all linear equations have prime-field coefficients; row-span identities and nullspace bases persist under extension.

## 5. Complete finite graph-certificate closure
For each G, construct projection matrix indexed by E. For 229 of the 234 support graphs the row space contains a coordinate vector for some e with C(e)=1, contradiction. For the remaining five, use the following nonzero determinant functional f on the coefficient vector.
Factor P over disjoint graph components. In tree component use the functional summing signed coefficients at exponents 1 except a single zero (one unmatched root); each coefficient is a unique tree orientation, and the signs are the permutations with the all-ones row assigned to root. This is exactly the determinant of the tree's row matrix augmented by its all-ones vector. For cyclic components of the five residual patterns other than the double edge, all bijective orientations have the same permutation sign (checked by explicit enumeration), so use the coefficient at all-ones exponents, which up to sign is its determinant. For the double edge use the coefficient of one squared coordinate, a nonzero product of two endpoint coefficients (no determinant needed for that component). By global independence of L and all u_i, every cyclic component row matrix is invertible, and the tree augmented by its all-ones vector is invertible: the full span splits into component spans, with the only missing dimension belonging to the tree. Hence the tensor product functional f is necessarily nonzero.
For two of the five graphs the projection-equation kernel already has f identically zero. For two more, express the kernel coefficients in a prime-field nullspace basis with free parameters. Use the quadratic constraints (i) coefficient array factors across components, hence every flattening 2x2 minor zero, and (ii) if two products of unique-orientation coefficients use identical multisets of endpoint choices at every row, they equal. Both constraints hold over every field. Their span as coefficient vectors of homogeneous degree-two polynomials in the free parameters contains f². Hence f=0, contradiction.
Only one graph remains, with edges (zero-based)
    (0,1), (2,3), (2,3), (4,5), (4,6), (5,6).
The nullspace has two free parameters alpha,beta, and explicit quadratic span includes alpha²-beta², while f is a nonzero multiple of alpha+beta. Thus f!=0 forces alpha=beta!=0 in char7. The sum of the two kernel basis vectors is a nonzero scalar multiple of the bounded coefficient vector of
    (x0-x1)(x2+2x3)(x2+4x3)(x4+x5)(x4+x6)(x5+x6).
This vector equality is checked exactly by coefficient multiplication. Every vertex has at most two incidences in this graph, so the ordinary polynomial has no exponent >=3 before truncation: equality of bounded coefficients is equality of ordinary polynomials. By unique factorization of the polynomial ring, up to scaling and permutation the u_i are exactly the six displayed factors (distinct and nonproportional). Rescaling each original row and permuting them preserves the supposed equation Q=cL^6 with c!=0, so assume those canonical u_i.
Take all 105 specializations to R4 with three pairs (opposite weights) and one singleton x_j→z. Then L maps to z, so Q maps to zero since z^6=0. In the projected product ∏(a_i z+u_i'), the coefficient of z y1²y2²y3 (and the two other permutations of the y-degrees) is an affine-linear function of the six unknown a_i, because only one factor can contribute the added a_i z term. With no added term the coefficient is that of ∏u_i'; the linear coefficient for a_i is that of z times the product of the other projected u_j. The 315 equations over F7 obtained in this way have an augmented pivot [0,0,0,0,0,0|1], checked by exact Gaussian elimination. Thus they are inconsistent over ANY field of characteristic seven, not only F7.
All 234 graphs lead to contradictions. This proves B. It is deliberately a hybrid proof: the finite calculation treats only prime-field matrices of linear or quadratic identities on arbitrary unknown extension-field coefficients; it does not assert that finite-field random tests imply arbitrary-field truth. The exact replay code below proves all finite identities used in the argument. No Lean checker was available.

## 6. What did not work / remaining
Important negative result: relying only on projections that kill L does not suffice. The final exceptional graph admits precisely the displayed sparse product as a possible nonzero kernel direction satisfying the required independence. The added affine-linear tests where L=z were necessary. This also explains why simply multiplying by L^6 is insufficient: the displayed exceptional product is annihilated by L^6. Do not repeat the mistaken projection-only or multiplication-only proof.
For arbitrary n, (A) is a new useful exclusion: after using the official column elimination, any minimal counterexample over the algebraic closure has every row of support >=3 and every nonzero column support >=4. For n=7 in char7 the additional full-row case is closed. For n=7 in characteristic zero or p>7, the previous Wilson multiplication injection closes any dense row too. Still need the no-dense-row cases, and char5 (including dense rows). There is no proof of the general arbitrary-order conjecture. The 7-row theorem is strictly conditional on the existence of a dense row in a suitable square minor in the stated characteristics.

## 7. Source audit and verification
Official target page rechecked 2026-12-17, parent R2 fetched (exact same blob as earlier), and [PR #251095](https://github.com/lefttosolve2/open-math-agents/pull/251095) remains open and unmerged; it proposes a separate characteristic split, no conflict introduced. Direct H2 agent.txt browser fetch not accessible. No official submission made. [Matrix Choosability, DeVos](https://www.sfu.ca/~mdevos/papers/pliant.pdf) gives the original Kahn conjecture 3.3. [Yang Yu, The Permanent Rank of a Matrix (Part Two)](https://www.preprints.org/manuscript/202603.0035) reports the earlier n<=5 verification (Hefetz). Literature search located no exact result here for the six/seven-form positive-characteristic cases, but novelty not certified. The [Saxton–Yu claimed characteristic-zero solution](https://itsdavis.com/solved-conjectures/results/saxton-yu/audit/) does not cover positive characteristic. Weak Strassen and 4x4 multiplication rank 47 still listed, but remain secondary because current exact reductions advance Kahn and those two problems need unrelated global arguments.
Friedland LEDGER (0643b36d55b85e788e4f2bf209ed410d3a61fad9), cross-notes (ab287443cf671c25645a39a7b96c9e5baef48a14), OtherProblems index (642229d6fe439d3eb8816db4d7e4415ef814e2bd), and preceding LeftToSolve ledger (1f07f9c133718e968bb92610629e099938271a36) read; no changes to earlier proofs, Friedland or Erdős1052. Specific transferred techniques are sparse graph decomposition, explicit projection/tensor coefficient maps and exact rank certificates; no unproved ATG claim used.
Next: formalize general support-two elimination (small coefficient argument), and independently replay the graph certificate. Focus on no-dense-row char7 and dense-row char5. Lean/lake not installed; no Lean kernel, lint, or axiom audit; no official finished proof/PR/merge claimed.

## 8. Exact replay
Python 3 standard library only. Both scripts are included below. The graph script computes every classification and verifies finite rank/span identities exactly; the separate ratio script tests the pair theorem over F7 independently. See §§2–5 for the logical lifting to all fields.

```text
trees {1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11} unicyclic {1: 1, 2: 2, 3: 4, 4: 9, 5: 20, 6: 49}
L multiplication deg6->7: rank 356, nullity 1 PASS
linear determinant functional ((1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6)) PASS
exceptional affine system 315 equations; augmented pivot 1=0 PASS
quadratic determinant functional ((0, 1), (2, 3), (2, 4), (3, 5), (4, 6), (5, 6)) PASS
quadratic determinant functional ((0, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6)) PASS
linear determinant functional ((0, 3), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6)) PASS
ALL 234 patterns proved {'unique monomial': 229, 'linear determinant': 2, 'canonical exception': 1, 'quadratic determinant': 2} PASS
F7 normalized tuples 16807 {1: 120, 2: 9900, 3: 5850, 4: 870, 5: 65, 6: 2} PASS
af8a21671599850dd0e08722ebd04a7fae464722857b18ca43e827d5cc70a7c1  check_kahn7_dense.py
9e38b329471c0705527c383fd5ccbad1dd3d7e50e6b1e42b451f5d22ae919845  check_kahn7_dense.log
e688f793c50042ca081e95fc46e4a8b53b71fdd51075e0af4c29064e01a3e0ac  check_kahn7_pair.py
bfa6c21ffbbe3cd0bc239e15b2aa8616e6d9944d72781c504222d05f58b8ac3d  check_kahn7_pair.log
```

```python
#!/usr/bin/env python3
from itertools import permutations,combinations,product
from math import prod
from collections import Counter,defaultdict
from functools import lru_cache
p=7;n=7
# Multigraphs: an edge (i,i) stands for a singleton support.
def canon(k,edges):
 deg=[0]*k
 for i,j in edges:deg[i]+=1;deg[j]+=1
 groups=[tuple(i for i in range(k) if deg[i]==d) for d in sorted(set(deg))]
 best=None
 for blocks in product(*(permutations(g) for g in groups)):
  perm=[0]*k
  for new,old in enumerate(sum(blocks,())):perm[old]=new
  E=tuple(sorted((min(perm[i],perm[j]),max(perm[i],perm[j])) for i,j in edges))
  if best is None or E<best:best=E
 return best
T={1:{()}}
for k in range(2,n+1):
 T[k]={canon(k,E+((i,k-1),)) for E in T[k-1] for i in range(k-1)}
U={k:{canon(k,E+((i,j),)) for E in T[k] for i in range(k) for j in range(i,k)} for k in range(1,n)}
# U up to 6, since there is at least one tree vertex.
print('trees', {k:len(v) for k,v in T.items()}, 'unicyclic', {k:len(v) for k,v in U.items()},flush=True)
items=sorted((k,E) for k,V in U.items() for E in V)
def unions(size,start=0):
 if size==0:yield ();return
 for j in range(start,len(items)):
  k,E=items[j]
  if k>size:break
  for rest in unions(size-k,j):yield ((k,E),)+rest
def graphs():
 for k in range(1,n+1):
  for E in sorted(T[k]):
   for us in unions(n-k):
    F=list(E);s=k
    for l,G in us:
     F.extend((i+s,j+s) for i,j in G);s+=l
    assert len(F)==n-1
    yield tuple(F)
# A projection uses two pairs and one triple. Direction weights for pair = (1,-1),
# triple = (1,t,-1-t), all t in F7; all kill L.
# For exponent e of degree6, coefficient in y1^2 y2^2 y3^2 is weight^e if group totals (2,2,2).
Es=[e for e in product(range(3),repeat=n) if sum(e)==n-1]
table={e:[] for e in Es}
for S in combinations(range(n),3):
 C=[i for i in range(n) if i not in S]
 for j in range(1,4):
  i,k=C[0],C[j];a,b=[l for l in C if l not in (i,k)]
  for t in range(p):
   w=[0]*n;w[i]=w[a]=1;w[k]=w[b]=-1
   w[S[0]]=1;w[S[1]]=t;w[S[2]]=-1-t
   for e in Es:
    if e[i]+e[k]==e[a]+e[b]==sum(e[q] for q in S)==2:
     v=1
     for l,d in enumerate(e):v=v*pow(w[l],d,p)%p
    else:v=0
    table[e].append(v)
def uniq_exp(G):
 C=Counter()
 for loc in product(*[(i,) if i==j else (i,j) for i,j in G]):
  e=tuple(loc.count(i) for i in range(n))
  if max(e)<=2:C[e]+=1
 return C
def insert(B,row):
 row=list(row)
 for j,b in sorted(B.items()):
  if row[j]:a=row[j];row=[(x-a*y)%p for x,y in zip(row,b)]
 j=next((j for j,x in enumerate(row) if x),None)
 if j is None:return False
 a=pow(row[j],-1,p);B[j]=[a*x%p for x in row];return True
def has(B,row):
 row=list(row)
 for j,b in sorted(B.items()):
  if row[j]:a=row[j];row=[(x-a*y)%p for x,y in zip(row,b)]
 return not any(row)
def comps(G):
 C=[];unseen=set(range(n))
 while unseen:
  S={min(unseen)}
  while True:
   T=S|{b for a,b in G if a in S}|{a for a,b in G if b in S}
   if T==S:break
   S=T
  unseen-=S;C.append(tuple(sorted(S)))
 return C
def sign(t):return (-1)**sum(t[i]>t[j] for i in range(len(t)) for j in range(i+1,len(t)))
def localfunctional(G,S):
 H=[(a,b) for a,b in G if a in S];L=Counter()
 if len(H)==len(S)-1:
  for loc in product(*[(i,) if i==j else (i,j) for i,j in H]):
   if len(set(loc))!=len(loc):continue
   root=next(j for j in S if j not in loc)
   e=tuple(int(j!=root) for j in S)
   L[e]+=sign((root,)+loc)
 elif len(S)==2 and len(H)==2 and H[0]==H[1]:
  L[(2,0)]=1
 else:
  # Check determinant sign agreement for every bijective orientation.
  assert len(H)==len(S)
  ss={sign(loc) for loc in product(*[(i,) if i==j else (i,j) for i,j in H]) if len(set(loc))==len(S)}
  assert len(ss)==1
  L[(1,)*len(S)]=1
 return L
# First, check the exact multiplication kernel over F7. Rank is stable over extensions.
A6=Es
A7=[e for e in product(range(3),repeat=n) if sum(e)==7]
B={}
for y in A7:
 insert(B,[int(all(a<=b for a,b in zip(x,y))) for x in A6])
assert len(A6)==357 and len(B)==356
print('L multiplication deg6->7: rank 356, nullity 1 PASS',flush=True)

def polynomial(A):
 C={(0,)*len(A[0]):1}
 for r in A:
  D=defaultdict(int)
  for e,c in C.items():
   for j,a in enumerate(r):
    if c*a%p and e[j]<2:
     f=e[:j]+(e[j]+1,)+e[j+1:]
     D[f]=(D[f]+a*c)%p
  C={e:c for e,c in D.items() if c}
 return C
def canonical_exception():
 U=[]
 for i,j,a,b in [(0,1,1,-1),(2,3,1,2),(2,3,1,4),(4,5,1,1),(4,6,1,1),(5,6,1,1)]:
  v=[0]*7;v[i]=a%p;v[j]=b%p;U.append(v)
 return U
def pairings(S):
 if not S:yield ();return
 for j in S[1:]:
  for tail in pairings([i for i in S if i not in (S[0],j)]):yield ((S[0],j),)+tail
# The last exceptional sparse product is determined (up to scalar) by its bounded coefficients.
# Actual rows M_i=a_i L+u_i. In the 3-pair-and-singleton specialization L=z,
# coefficient with z-degree1 is affine-linear in the a_i.
def exceptional_linear_contradiction(U):
 B={};num=0
 for z in range(7):
  for P in pairings([i for i in range(7) if i!=z]):
   A=[[(r[i]-r[j])%p for i,j in P]+[r[z]] for r in U]
   D=polynomial(A)
   for k in range(3):
    e=tuple(1 if j==k else 2 for j in range(3))+(1,)
    vals=[]
    for r in range(6):
     F=polynomial([([0,0,0,1] if i==r else row) for i,row in enumerate(A)])
     vals.append(F.get(e,0))
    insert(B,vals+[(-D.get(e,0))%p]);num+=1
 assert 6 in B and B[6]==[0]*6+[1]
 print('exceptional affine system',num,'equations; augmented pivot 1=0 PASS',flush=True)
counts=Counter()
for G in graphs():
 C=uniq_exp(G);E=sorted(C);B={}
 for row in zip(*(table[e] for e in E)):
  insert(B,row)
  if len(B)==len(E):break
 if any(has(B,[int(i==j) for j in range(len(E))]) for i,e in enumerate(E) if C[e]==1):
  counts['unique monomial']+=1;continue
 free=[i for i in range(len(E)) if i not in B];K=[]
 for j in free:
  v=[0]*len(E);v[j]=1
  for i,b in sorted(B.items(),reverse=True):v[i]=-sum(x*y for x,y in zip(b,v))%p
  # independent verification of nullspace against every projection row
  assert all(sum(x*y for x,y in zip(row,v))%p==0 for row in zip(*(table[e] for e in E)))
  K.append(v)
 lin=list(zip(*K));d=len(K);pairs=[(i,j) for i in range(d) for j in range(i,d)]
 def pm(a,b):return [(a[i]*b[j]+(a[j]*b[i] if i!=j else 0))%p for i,j in pairs]
 cs=comps(G)
 # determinant functional only used for the listed patterns with odd cycles,
 # except the double edge where the nonzero square coefficient is used.
 ls=[localfunctional(G,S) for S in cs]
 f=[prod(L[tuple(e[j] for j in S)] for L,S in zip(ls,cs))%7 for e in E]
 ff=[sum(x*y for x,y in zip(f,k))%7 for k in K]
 if not any(ff):
  print('linear determinant functional',G,'PASS',flush=True)
  counts['linear determinant']+=1;continue
 qB={}
 for S in cs:
  T0=tuple(i for i in range(n) if i not in S)
  vv={(tuple(e[j] for j in S),tuple(e[j] for j in T0)):lin[k] for k,e in enumerate(E)}
  A=sorted(set(i for i,j in vv));D=sorted(set(j for i,j in vv))
  # Across components the coefficient array is an outer product (including coefficients
  # of nonunique orientations), so every such 2x2 minor is zero.
  for a,b in combinations(A,2):
   for c,d0 in combinations(D,2):
    insert(qB,[(x-y)%p for x,y in zip(pm(vv[a,c],vv[b,d0]),pm(vv[a,d0],vv[b,c]))])
 # Unique orientation coefficient products agree if their multisets of row choices agree.
 single={tuple(loc.count(i) for i in range(n)):loc for loc in product(*[(i,) if i==j else (i,j) for i,j in G]) if max(loc.count(i) for i in range(n))<=2 and C[tuple(loc.count(i) for i in range(n))]==1}
 seen={}
 for i,e in enumerate(E):
  if e not in single:continue
  for j,f0 in enumerate(E[:i+1]):
   if f0 not in single:continue
   key=tuple(tuple(sorted((a,b))) for a,b in zip(single[e],single[f0]))
   v=pm(lin[i],lin[j])
   if key in seen:insert(qB,[(x-y)%p for x,y in zip(v,seen[key])])
   else:seen[key]=v
 if has(qB,pm(ff,ff)):
  print('quadratic determinant functional',G,'PASS',flush=True)
  counts['quadratic determinant']+=1;continue
 # Last case: two kernel parameters alpha,beta satisfy alpha^2=beta^2;
 # determinant functional is a nonzero multiple of alpha+beta.
 assert G==((0,1),(2,3),(2,3),(4,5),(4,6),(5,6))
 assert d==2 and has(qB,[1,0,6]) and ff[0]==ff[1]!=0
 # determinant functional nonzero forces alpha=beta!=0.
 v=[(a+b)%p for a,b in lin];U=canonical_exception();D=polynomial(U)
 assert set(D)<=set(E)
 j=next(j for j,e in enumerate(E) if D.get(e,0))
 c=v[j]*pow(D[E[j]],-1,p)%p
 assert c and all(x==c*D.get(e,0)%p for x,e in zip(v,E))
 # Here all source degrees are bounded before reduction: maximum vertex incidence is 2.
 assert max(sum(i in edge for edge in G) for i in range(7))<=2
 exceptional_linear_contradiction(U)
 counts['canonical exception']+=1
assert counts=={'unique monomial':229,'linear determinant':2,'quadratic determinant':2,'canonical exception':1}
print('ALL 234 patterns proved',dict(counts),'PASS',flush=True)
```

```python
from itertools import product
from collections import Counter
from math import factorial,prod
from random import Random
p=7
E=[e for e in product(range(3),repeat=7) if sum(e)==12]
def check(a):
 C=[]
 for e in E:
  f=[1]+[0]*6
  for i in range(7):
   for _ in range(e[i]):
    for j in range(6,0,-1):f[j]=(f[j]+a[i]*f[j-1])%7
  C.append(f[6])
 return any(C)
def parts(n,m):
 if n==0:yield ();return
 for k in range(min(n,m),1-1,-1):
  for a in parts(n-k,k):yield (k,)+a
rng=Random(123)
counts=Counter()
for t in product(range(7),repeat=5):
 a=(0,1)+t
 assert check(a)==(max(Counter(a).values())<=4),a
 counts[max(Counter(a).values())]+=1
print('F7 normalized tuples',sum(counts.values()),dict(sorted(counts.items())), 'PASS',flush=True)
```
