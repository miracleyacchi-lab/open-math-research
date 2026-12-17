# Kahn permanent conjecture: complete order-six paper proof, including characteristic five
Checkpoint 2026-12-17 JST. This is a proof on paper of the unrestricted six-form statement, not a proof of the arbitrary-order conjecture, not a Lean-checked result, and not a claim of historical priority.

## 1. Statement and dependencies

For every field F, every m >= 6 and six independent homogeneous linear forms in m variables, their product is nonzero in R_m = F[x_1,...,x_m]/(x_1^3,...,x_m^3). Together with [KAHN5](KAHN5-20261217.md), this proves the Kahn permanent conjecture for every square matrix of order at most six, over every field.

Use [KAHN6](KAHN6-20261217.md), exact blob 433478c9041cf827bbc99aeaabfc0ef6a0d59786, for characteristics other than five and the characteristic-five dense-row reduction. Its §1 reduces to an invertible 6x6 matrix by choosing an invertible minor, and, over the algebraic closure, eliminates columns of support 1,2,3 using the official R2 eliminator and the five-form theorem. Its §3 excludes support-four and support-five rows; hence counting nonzeros guarantees a fully supported row. No unproved statement of arithmetic tensor geometry is used.

Fix such a hypothetical vanishing product in characteristic five. Scale the variables to write the full row as L=x_1+...+x_6. Write the other five independent rows as M_1,...,M_5 and Q=product(M_i). By the previously proved Boolean inclusion-rank kernel formula (KAHN5 §6, KAHN6 §4), LQ=0 implies Q=L^4 N for a linear form N. By the five-form theorem Q!=0, so N is not proportional to L. All linear forms T in any cube quotient in characteristic five satisfy T^5=0 (Frobenius). In particular,
    L^4 M_i^4 N = Q M_i^4 = 0  for every i.                    (1)
We prove that these identities and independence, together with Q=L^4 N, lead to a contradiction.

## 2. Two elementary multiplication facts in characteristic five

(A) If B is fully supported in s>=3 variables, then the annihilator of B^4 on linear forms in their cube algebra is exactly F B. Scale B to the all-ones form. Restrict to any three variables by setting the others to zero. If V has coefficients v_i in those three variables, coefficients of the three monomials of pattern (2,2,1) in B^4 V are respectively nonzero scalar multiples of 2(v_1+v_2+v_3)-v_k, k=1,2,3. Vanishing forces all three v_i equal. Every triple yields the same condition on its coefficients, so V is proportional to B. Conversely B^5=0.

(B) Suppose B is fully supported in four variables and C is not proportional to B. Then B^4 C^2 !=0 in their cube algebra. Scale variables to make B all-ones and denote C's coefficients by r_i. For e_i<=2 and sum e_i=6, the coefficient of x^e in B^4 C^2 is a nonzero scalar 4!2!/product(e_i!) times [t^2] product_i(1+r_i t)^{e_i}. Take a list of eight labelled occurrences, two of each r_i, and for D a subset of labels of size 2,3,4 let P_D(t) be the product over labels outside D. The supposed vanishing says [t^2]P_D=0 for every size-two D. For a size-three D containing labels d,d' of distinct values, subtraction of P_(D minus d) and P_(D minus d') yields (r_d-r_d')t P_D; thus [t]P_D=0. Take a size-four D consisting of two copies each of two distinct values (possible since C not proportional). Every size-three subset of D contains distinct values, so another subtraction implies (r_d-r_d')[t^0]P_D=0 for distinct d,d'. But the constant coefficient [t^0]P_D=1. Contradiction. 

## 3. Pair-kernel theorem (all characteristic-five fields)

For L=sum x_i and M=sum a_i x_i independent in six variables, let h be the maximum multiplicity of any one value among a_1,...,a_6. In (R_6)_1, the kernel of multiplication by L^4 M^4 is exactly:

* h<=3: span(L,M), dimension 2 (rank 4).
* h=4: span(L,x_i,x_j), dimension 3, where i,j are the two indices outside the multiplicity-four group (rank 3).
* h=5: all linear forms (rank 0).

Independence makes h<=5. Replacing M by B=M-aL for any scalar a does not change L^4 M^4: every other term in the binomial expansion contains L^5. This also shows that L,M belong to the kernel.

If h=5, choose a the repeated value; B is supported on a single variable, so B^4=0. If h=4, B is supported exactly on two variables i,j, and B^4=6 b_i^2 b_j^2 x_i^2 x_j^2 (coefficient nonzero). The product L^4 B^4 therefore equals this monomial times the fourth power of the sum of the other four variables. Multiplication by N kills the i,j coordinates of N automatically; on the other four variables its vanishing is characterized by (A). This gives the stated kernel.

For h=3, select the group S of three equal ratios a and its complement T, each of size three. Write L=A+C, A=sum_S x_i, C=sum_T x_i. Then B=M-aL is fully supported on T, and write N=U+V split on S,T. If L^4 B^4 N=0, its S-degree-five component is A^4 U B^4. Here B^4!=0 and the tensor decomposition R_6=R_S tensor R_T is a tensor product over F, hence A^4 U=0. By (A), U=cA. Subtract cL from N (it is in the kernel). Now N=V' on T; the S-degree-four term is A^4 B^4 V', making B^4 V'=0. By (A), V' is proportional to B. Thus N in span(L,B)=span(L,M).

For h=2, let S be a two-element equal-ratio group and T the four remaining variables; split A,C,B,U,V as above. B fully supported on T, and C not proportional to B, since the other four ratios cannot all be equal. The S-degree-three component of L^4 B^4 N is
    4 A^3 (C B^4 V) + 6 (A^2 U)(C^2 B^4).
By (B), C^2 B^4 is nonzero. Project the degree-three S-space onto its quotient by span(A^3). Tensoring over the field forces A^2 U proportional to A^3. For A=x+y, multiplication by A^2 from degree one to degree three in R_2 has matrix [[2,1],[1,2]] in the evident bases, determinant 3, nonzero in characteristic five. Thus U is proportional to A. Subtract a suitable multiple of L from N, and compare S-degree-four; A^4 is nonzero and B^4 V'=0. Again (A) proves the claim.

For h=1 all six ratios are distinct. Write N=sum n_i x_i. We prove any three points (a_i,n_i),(a_j,n_j),(a_k,n_k) are collinear. Fix such a triple and let b,c,d be the three complementary ratios. Consider choosing one ratio z among {a_i,a_j,a_k} as a target (say z=a_k). Merge the other two coordinates by the valid cube-algebra homomorphism x_j -> t x_i with t=(z-a_i)/(a_j-z); 1+t !=0. The combined coordinate can be rescaled by 1+t. The resulting five-variable L is all-ones; the ratios of the new M have exactly one double value z (the merged coordinate and k) and the other three are b,c,d. The coefficients of N on the two double-ratio coordinates are respectively (n_i+t n_j)/(1+t), n_k.
In this five-variable quotient the identity L^4 M^4 N=0 persists. Set S equal to the two double-ratio coordinates, T equal to the others, B=M-zL. The S-degree-three equation is exactly the equation in the h=2 case. Here C^2 B^4 lies in the one-dimensional top-degree-six space of R_T, so we need nonzero coefficient. After scaling B to sum of the T variables, the coefficient is a nonzero scalar times
    r_b^2+r_c^2+r_d^2 - r_b r_c-r_b r_d-r_c r_d,
where r_w=1/(w-z); this follows from the bounded multinomial formula in (B) with all three exponents equal to 2 (4=-1 in characteristic five). The expression equals half the sum of the three squared differences of the r's. With common denominator ((b-z)(c-z)(d-z))^2 its numerator is
    H(z)= ((b-c)^2(d-z)^2+(b-d)^2(c-z)^2+(c-d)^2(b-z)^2)/2.
It has degree at most two and H(b)=(b-c)^2(b-d)^2!=0. Thus at least one of the three distinct target values is not a root. At this target the S-degree-three equation projects as before and the invertible 2x2 matrix forces the two N-coefficients to agree. This equality is precisely collinearity of the original three points. Since the triple was arbitrary and the first coordinates all distinct, all six points lie on one affine line n_i=u+v a_i. Hence N=uL+vM. This finishes the proof over arbitrary fields of characteristic five, including the algebraic closure. It does not rely on exhaustive testing over a prime field.

## 4. Finish the order-six theorem

Call M_i far if its maximum coefficient multiplicity relative to L is at most three. By (1) and §3, any far row lies in span(L,N) (since N is not proportional to L), and there is at most one far row by independence. All other rows are near: write M_i=a_i L+u_i, where u_i is supported on exactly one or two coordinates (outside the repeated value group). The u_i of any collection of near rows are independent modulo F L. For a support-two u_i with support P_i, (1) implies N in F L+F^{P_i}, where F^{P_i} denotes the span of the two coordinate forms.

We also exclude any actual row supported on only one coordinate: if some M_i=b x_j, the coefficient of x_j^1 in the full product is b times the product of the other five rows restricted to x_j=0. Those five restrictions are independent, since the original six rows including x_j are independent. The five-form theorem contradicts vanishing. This exclusion is about actual rows, not the u_i.

### 4a. N is a coordinate direction modulo L

Suppose N=cL+d x_j with d!=0. A far row would lie in span(L,x_j), actually near, a contradiction. Every support-two u_i must include j, since x_j cannot lie in F L+F^{P_i} for a two-element P_i not containing j (compare a coordinate outside P_i union {j}, then compare j). Thus every u_i can be supported on {j,k_i} for some k_i!=j.

Restrict x_j=0, writing primes for the images in R_5. We obtain Q'=0 since Q=L^4 N and (L')^5=0. By the five-form theorem, the five M_i' are dependent. The restriction map on linear forms has kernel F x_j, so x_j belongs to span(M_1,...,M_5). Moreover L' is not in the span of the M_i': otherwise a lift would place L in span(M_1,...,M_5,x_j)=span(M_1,...,M_5), contradicting independence. In particular no u_i can have only j in its support: it would give M_i'=a_i L', forcing a_i=0 and making M_i an actual support-one row, already excluded.

Consequently each M_i'=a_i L'+b_i x_(k_i) with b_i!=0. Each index k_i can appear at most twice; three appearances would put their original rows and L in the space span(L,x_j,x_(k_i)) of dimension three, contradicting independence of these four vectors. The monomial T=product_i x_(k_i) is therefore a nonzero bounded degree-five monomial in R_5. Multiplying Q'=0 by (L')^4 and using (L')^5=0 gives
    0=(L')^4 Q'=(product_i b_i)(L')^4 T.
But (L')^4 T!=0: the remaining capacities of the five coordinate exponents total 10-5=5, so choose an exponent vector of total four within those capacities. Its coefficient in (L')^4 is 4!/product(e_i!), nonzero in characteristic five. Multiplication by the fixed monomial T preserves the distinctness of its surviving exponents. Contradiction.

### 4b. N is not any coordinate direction modulo L

If two support-two u_i have different supports P_i,P_k, then
    (F L+F^{P_i}) intersect (F L+F^{P_k})
      = F L+F^{P_i intersect P_k}.
Indeed a difference of representations is a multiple of L supported on their union of size at most four, and L has six nonzero entries. The multiple must vanish. An intersection of different 2-sets contains at most one coordinate, contradicting the assumption on N. Thus all support-two u_i share one fixed pair P, if any exist.

If there is a far row and at least one support-two u_i, then N in F L+F^P and the far row in span(L,N) would make it near. Hence with a far row there are four single-coordinate u_i. When there is no far row, at most two u_i have support two because their support is the same pair and they are independent modulo L. Thus either four or more u_i are single-coordinate, or exactly two u_i have support two with the same pair P and three have singleton supports outside P. In the latter case the singleton supports are distinct and outside P by the independence modulo L.

We rule out both cases by a coordinate-pair specialization. Partition the six indices into three pairs and map the two variables in each pair to y_h and -y_h, respectively, in R_3. This is an algebra homomorphism because each image cubes to zero; it maps L to zero. Therefore the image of Q=L^4 N must be zero. All near rows map to their u_i.

* Four single-coordinate differences: choose four of them with support set S of size four. Let M be the remaining original row, with coefficients m_i. It is not proportional to L (independence), so some i in S and j outside S have m_i!=m_j (otherwise all cross comparisons equal force all six values equal). Pair i,j; pair the second outside index with another member of S; pair the remaining two members of S. Label the three target variables y_1,y_2,y_3 in that order. The image of the four near rows' product is a nonzero scalar times y_1 y_2 y_3^2. The coefficient of y_1 in the image of M is nonzero, hence the image of Q contains the monomial y_1^2 y_2 y_3^2 with nonzero coefficient. Contradiction. This includes the case of five singleton differences.
* Two support-two differences with common P={i,j}: their two coefficients on i are nonzero; the product of these two u_i has nonzero coefficient of x_i^2. Pair i with the unique coordinate outside P and outside the three singleton supports. Pair j with one singleton support, and pair the other two singleton supports together. The latter three singleton factors map to a nonzero scalar times y_2 y_3^2. The coefficient of y_1^2 in the image of the pair of support-two factors is their nonzero coefficient product on i. Thus y_1^2 y_2 y_3^2 has nonzero coefficient in the image of Q. Contradiction.

This exhausts all possibilities for N modulo L. The supposed characteristic-five six-form counterexample does not exist. The reductions in §1 cover arbitrary ambient dimension and fields, so the six-form theorem is proved on paper without characteristic or zero-pattern assumptions. QED.

## 5. Source/novelty and exact scope

Official [target](https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2) still lists this as a proof step. The actual theorem concerns arbitrary order; the order-six result does not close it. The previously inspected exact R2 Lean blob was 609a14c66abd93a759a1703c580de0a840e7cfc3. Current fetch of that file hit HTTP 429, so no claim that its current blob was independently rechecked today; the already archived source and public problem page were used. Open [PR #251095](https://github.com/lefttosolve2/open-math-agents/pull/251095) was successfully rechecked, still open and not merged; its proposed split is independent of today's order-six proof. No competing PR or lease requested.

Yang Yu, [The Permanent Rank of a Matrix (Part Two), v1](https://www.preprints.org/manuscript/202603.0035), posted March 2 2026, explicitly reports Hefetz's unpublished order-five proof of A2. Earlier KAHN5 is therefore not claimed novel. No order-six result was identified in the checked sources, but absence from a search is not a proof of priority. The [Dec 14 2026 Saxton–Yu project proof claim](https://itsdavis.com/solved-conjectures/results/saxton-yu/) would cover characteristic zero at all orders; it remains unformalized and does not cover positive characteristic. Accordingly novelty investigation should focus on positive characteristic and the explicit pair-kernel theorem. Wilson's inclusion-matrix theorem is a known result and was used in the earlier kernel formula, not rediscovered here.

This is a genuine field-general proof chain in the stated bounded order, not finite-field extrapolation. The tensor method actually used is the multigraded decomposition R_{S union T}=R_S tensor R_T over F and explicit quotient maps pairing coordinates, together with coefficient identities and five-form nonvanishing. No theorem of arithmetic tensor geometry is assumed without proof. There is no Lean executable/lake in this environment, so no official proof, lint or axiom audit was run. No claim of resolving Kahn in general, submitting, merging, or determining priority.

Next: independent proof audit and formalize the pair lemma with bounded multinomial expansions and small explicit matrices; generalize row-pair rigidity beyond n=6 or move to n=7. For n>=7 a new obstruction is the higher-degree kernel of multiplication by a dense row, and for larger n the dense-column bound alone does not guarantee a fully supported row. No solved n>=7 cases are implied by this work.

The Friedland and CrossResearch notes were read from blobs 0643b36d55b85e788e4f2bf209ed410d3a61fad9 and ab287443cf671c25645a39a7b96c9e5baef48a14; OtherProblems index was rechecked at 642229d6fe439d3eb8816db4d7e4415ef814e2bd. None of these records or Erdős1052 was changed.

## 6. Independent exact regression and replay

The following checks compute bounded multinomial coefficients and exact matrix rank over F5/F25, all normalized F5 tuples, and all multiplicity partitions sampled over F25 (120 per partition). Structured six-row regressions independently multiply in the cube algebra, rather than using the new proof. They are checks, not substitutes for §§2–4.

```text
F5 all 625 normalized tuples: max-multiplicity counts {2: 354, 3: 234, 4: 35, 5: 2} PASS
F25 stratified counts {1: 120, 2: 360, 3: 360, 4: 240, 5: 120} PASS
six-form regression F5 {0: 379, 1: 393, 2: 21, 3: 197, 4: 93} 1083 PASS
six-form regression F25 {0: 476, 1: 477, 2: 36, 3: 357, 4: 183} 1529 PASS
51ddb2d6146aecd739cf698fe731a8ebac5cb65487f526cac968cef927bb28b3  check_kahn6_p5.py
1c1534d5e22a6d9be221b21296ab3081e34071ba110f0e72e5759aaeda3d8004  check_kahn6_p5.log
```

```python
#!/usr/bin/env python3
from itertools import product, permutations
from collections import Counter
from random import Random
from math import factorial
# F25 = F5[t]/(t^2-2), 2 nonsquare in F5.
def add(x,y):return (x+y)%5+5*((x//5+y//5)%5)
def mul(x,y):
 a,b=x%5,x//5;c,d=y%5,y//5
 return (a*c+2*b*d)%5+5*((a*d+b*c)%5)
ADD=[[add(x,y) for y in range(25)] for x in range(25)]
MUL=[[mul(x,y) for y in range(25)] for x in range(25)]
NEG=[next(y for y in range(25) if ADD[x][y]==0) for x in range(25)]
INV=[0]+[next(y for y in range(1,25) if MUL[x][y]==1) for x in range(1,25)]
def rank(M):
 M=[list(r) for r in M]; i=0
 for j in range(len(M[0])):
  k=next((k for k in range(i,len(M)) if M[k][j]),None)
  if k is None:continue
  M[i],M[k]=M[k],M[i]
  a=INV[M[i][j]];M[i]=[MUL[a][v] for v in M[i]]
  for k in range(i+1,len(M)):
   a=NEG[M[k][j]]
   if a:M[k]=[ADD[v][MUL[a][w]] for v,w in zip(M[k],M[i])]
  i+=1
  if i==len(M):break
 return i
E8=[e for e in product(range(3),repeat=6) if sum(e)==8]
E9=[e for e in product(range(3),repeat=6) if sum(e)==9]
den={e:(factorial(4)**2//1) for e in []}
scalars={e:(factorial(4)**2 * pow(__import__('math').prod(factorial(k) for k in e),-1,5))%5 for e in E8}
def independent_pair_rank(a):
 # Independent bounded multinomial expansion of L^4 M^4.
 C={}
 for e in E8:
  v=[1,0,0,0,0]
  for k in range(6):
   for _ in range(e[k]):
    for j in range(4,0,-1):v[j]=ADD[v[j]][MUL[v[j-1]][a[k]]]
  C[e]=MUL[scalars[e]][v[4]]
 mat=[[C[e[:j]+(e[j]-1,)+e[j+1:]] if e[j] else 0 for j in range(6)] for e in E9]
 return rank(mat)
def check(a):
 m=max(Counter(a).values());r=independent_pair_rank(a)
 assert r==({5:0,4:3}.get(m,4)),(a,m,r)
 return m
counts=Counter()
for t in product(range(5),repeat=4):counts[check((0,1)+t)]+=1
print('F5 all 625 normalized tuples: max-multiplicity counts',dict(sorted(counts.items())), 'PASS',flush=True)
rng=Random(20261217)
counts=Counter()
# cover every multiplicity partition with independent ratios, including all distinct
def partitions(n,m=6):
 if not n:yield ();return
 for k in range(min(n,m),1-1,-1):
  for p in partitions(n-k,k):yield (k,)+p
for p in partitions(6):
 if p==(6,):continue
 for _ in range(120):
  a=[v for v,k in zip(rng.sample(range(25),len(p)),p) for _ in range(k)]
  rng.shuffle(a);counts[check(tuple(a))]+=1
print('F25 stratified counts',dict(sorted(counts.items())), 'PASS',flush=True)
# Six-form nonvanishing for random full-rank matrices with rows close to a full row.
def bounded(A):
 C={(0,)*6:1}
 for row in A:
  D={}
  for e,c in C.items():
   if c:
    for j,a in enumerate(row):
     if a and e[j]<2:
      f=e[:j]+(e[j]+1,)+e[j+1:]
      D[f]=ADD[D.get(f,0)][MUL[c][a]]
  C=D
 return any(C.values())
for q in (5,25):
 counts=Counter()
 for typ in range(5):
  for _ in range(500):
   A=[[1]*6]
   for i in range(5):
    if typ==0:r=[rng.randrange(q) for j in range(6)]
    elif typ==1:r=[rng.randrange(1,q) for j in range(6)]
    else:
     r=[rng.randrange(q)]*6
     if typ==2:inds=rng.sample(range(6),1)
     elif typ==3:inds=rng.sample(range(6),2)
     else:inds=[0,rng.randrange(1,6)]
     for j in inds:r[j]=rng.randrange(q)
    A.append(r)
   if rank(A)!=6:continue
   assert bounded(A),(q,typ,A)
   counts[typ]+=1
 print('six-form regression F'+str(q),dict(sorted(counts.items())),sum(counts.values()),'PASS',flush=True)
```
