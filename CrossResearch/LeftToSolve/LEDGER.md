# Left to Solve cross-research ledger

## 2026-12-17 JST — first pass: Kahn permanent conjecture

No full open-problem solution, Lean/kernel check, or claim of historical priority is made here. This is a research record, not an official LTS submission. Friedland and Erdős1052 are not being pursued in this workstream.

### Source and candidate audit

- Existing research consulted: [Friedland LEDGER](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Friedland/LEDGER.md) blob `0643b36d55b85e788e4f2bf209ed410d3a61fad9`; [TensorRank-UnitaryPerfect-ProofNotes](https://github.com/miracleyacchi-lab/open-math-research/blob/main/CrossResearch/2026-12-16/TensorRank-UnitaryPerfect-ProofNotes.md) blob `ab287443cf671c25645a39a7b96c9e5baef48a14`; [OtherProblems index](https://github.com/miracleyacchi-lab/open-math-research/blob/main/OtherProblems/DEDUP_RESEARCH_INDEX_20261203.md) blob `642229d6fe439d3eb8816db4d7e4415ef814e2bd`. Reused concepts: tensor flattening, derivative rank and support tests, sparse block decomposition. The argument below does not assume a Friedland endpoint, any unverified assertion in the ledger, or the arithmetic tensor geometry comparison theorem; the latter's planar cut bound in the cross-notes is not itself a permanent certificate. The exact ATG original preprint was not accessible through web lookup in this run.
- Main target: [opg-the-permanent-conjecture.R2.H2](https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2); parent [Kahn permanent conjecture](https://lefttosolve.com/p/opg-the-permanent-conjecture); [original Open Problem Garden](https://www.openproblemgarden.org/op/the_permanent_conjecture), [Matt DeVos, Matrix Choosability, Conj. 3.3](https://www.sfu.ca/~mdevos/papers/pliant.pdf). The parent demands a nonzero permanent of some n-column selection of [A A] for every invertible n x n matrix over every field. R2.H2 asks for nonmembership of the row-linear-form product in the variable-cube ideal for arbitrary independent rows over an algebraically closed field, under a column-support condition: each nonzero column has >=4 nonzero entries. It is displayed open. A root proof would duplicate existing reductions. R1 source blob `b842b6a5f2f411712436ef5985244db63a5242b1` reduces to finite fields with characteristic >=5 and n>=4 (existing dimension-three and characteristic 2,3 arguments). R2.H1 proof blob `542b86c3a80b63da419b47a2d0a5fc6938ae84ee` is on main, proving that nonmembership implies the desired permanent selection. R2 itself is described in the official agent brief and step page; direct source fetch hit 429. [Root agent brief](https://lefttosolve.com/p/opg-the-permanent-conjecture/agent.txt) (generated Dec 14) records prior failed attempts, and the live/cached step page shows the task open. Individual current upstream PR checks could not be completed after rate limiting. No submission.
- Very recent [Saxton–Yu audit](https://itsdavis.com/solved-conjectures/results/saxton-yu/audit/) claims a characteristic-zero solution including Kahn, explicitly excludes finite fields. This external proof was not independently validated. Do not claim novelty for characteristic zero; prioritize characteristic p>=5, including algebraic closures, which is still exposed by the parent statement and R1. Searches for Kahn/permanent/dimension four did not identify an earlier proof in positive characteristic, but this is not exhaustive priority certification.
- Secondary [mo-444412 weak Strassen](https://lefttosolve.com/p/mo-444412) difficulty 48/100 as listed, actual research difficulty very high: a uniform improvement on 1/2 over real 3-tensors. [Buczyński–Postinghel–Rupniewski (2019)](https://doi.org/10.1137/19M1243099) settle small-summand additivity (one rank <=6); hence avoid claiming small cases new. A substitution bound is below.
- [Determinantal conjecture](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture) listed 60/100, actual high. [R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/DeterminantalConjecture.determinantal_conjecture.R1.lean) already builds the signed permutation expansion, nonnegative subset incidences and lifted facets. Research would need a new facet or coupling theorem; do not duplicate the R1 argument.
- [4x4 matrix multiplication 47 multiplications char 0](https://lefttosolve.com/p/aist-rank-4x4-matrix-multiplication-char0) listed 100/100. Discrete lifting from characteristic 2 is not justified. Defer.
- [Maximal rank of cubic tensors](https://lefttosolve.com/p/Arxiv.0805.3777.isMaxRank_cube) asks for an exact function (existing bounds insufficient), is in Friedland's source paper, and is deferred to avoid overlap.
- Selection: Kahn main; weak Strassen secondary only; other candidates remain reserve, not predictions of quick solutions. Kahn has a small exact derivative obstruction that can be tested and extended and is directly on the existing open residual. No difficulty percentages invented.

### A. Unconditional four-form theorem (paper proof, not Lean)

Let F be ANY field, m>=4, and L_1,...,L_4 four independent homogeneous linear forms in F[x_1,...,x_m]. Set I=(x_1^3,...,x_m^3). Then their product P is not in I. Thus the n=4 square Kahn statement holds over every field, and the 4-row slice of the rectangular R2.H2 holds without the column-support or algebraic-closure conditions.

Proof in characteristics 2 and 3: for p=2 or 3 the ideal (x_i^p) is invariant under any invertible linear change of variables by Frobenius and its inverse. Extend the four L_i to a basis of linear forms; the product of the first four coordinate variables is nonzero modulo (x_i^p), hence P is also nonzero modulo (x_i^p). Since I is contained in (x_i^p), the conclusion follows. For the root in characteristic 2 the ordinary determinant itself equals the permanent.

Proof otherwise: 2,3 are invertible. If P belongs to I, homogeneity gives an exact expansion
  P = sum_i a_i x_i^4 + sum_{i!=j} b_ij x_i^3 x_j.
Extend L_i to a basis of all m linear forms and let v^(1),...,v^(m) be the dual basis of directions, i.e. differentiation D_v sends the basis form L_i to delta. Thus D_v^2 P=0 for each of these directions (P is linear in each L_i). Let u_i=(v_i^(k))_{k=1}^m be the ith row of the invertible direction matrix V. The rows u_i are independent and in particular nonzero.

From the coefficient of x_i x_j (i!=j) in D_v^2 P, divided by 6, for every k:
  b_ij (u_i[k])^2 + b_ji (u_j[k])^2 = 0.
If b_ij != 0 then b_ji != 0 (otherwise u_i=0). Moreover the support sets of u_i and u_j coincide. From the coefficient of x_i^2, divided by 6, for every k:
  u_i[k] * (2 a_i u_i[k] + sum_{j!=i} b_ij u_j[k]) = 0.
For k in the support of u_i, the bracket is zero by cancellation. For k outside that support, each nonzero b_ij multiplies a zero u_j[k], by the support equality just proved; hence the bracket is zero there too. Therefore
  2 a_i u_i + sum_{j!=i} b_ij u_j = 0
as a vector. Independence implies a_i=0 and b_ij=0 for all i,j. This contradicts P!=0 (product of nonzero polynomials over a field). QED.

Connection to root: a nonzero bounded-exponent monomial (all e_j<=2, sum e_j=4) of P yields the selected multiset of columns. For a square A its permanent is coefficient(P,x^e)*prod_j(e_j!), by expansion and the multiplicity of assignments to labeled slots. This factor is nonzero in characteristic !=2. In characteristic 2 use A itself. The selected column multiset can be injected in the two labeled copies since e_j<=2. This is the same bridge already Lean checked in R2.H1; no duplicate implementation needed.

The proof is not a finite cutoff extrapolation: it applies over every field, every ambient dimension m, exactly four independent forms. The unrestricted number of forms remains open. The argument actually proves the kernel statement: the space of degree-four polynomials supported in I has zero intersection with the polynomials annihilated by D_v^2 for an arbitrary basis v, in characteristic !=2,3.

### B. Five-form obstruction (conditional paper lemma; main next step)

Let L_1,...,L_5 be independent forms, m>=5, characteristic not 2 or 3. Use the same dual direction basis and its row vectors u_i. Write u_i^2 and u_i u_j for coordinatewise products. Suppose:
1. any three distinct u_i^2,u_j^2,u_k^2 are linearly independent;
2. for any i!=j the three rows u_i^2,u_i u_j,u_j^2 are linearly independent.
Then P=prod L_i is not in I.

Proof: in degree 5 every forbidden monomial has a unique exponent >=3. Thus write
  P=sum_i a_i x_i^5 + sum_{i!=j} b_ij x_i^4 x_j
    + sum_{i!=j} c_ij x_i^3 x_j^2
    + sum_i sum_{j<k, j,k!=i} d_i,jk x_i^3 x_j x_k.
D_v^2 P=0 for each basis direction. In the coefficient of x_i x_j x_k (distinct), divide by 6 to obtain d_i,jk u_i^2 + d_j,ik u_j^2 + d_k,ij u_k^2=0. Assumption 1 forces all d=0. Next coefficient of x_i^2 x_j (i!=j), divided by 6, gives 2 b_ij u_i^2 + 2 c_ij u_i u_j + c_ji u_j^2=0. Assumption 2 forces all b and c=0. P is then a sum of pure fifth powers. If char !=5, the coefficient of x_i^3 in D_v^2 P gives 20 a_i v_i^2=0, and since u_i!=0 one gets all a_i=0, contradiction. If char=5, D_v P=0 for all v, whereas the direction dual to L_1 gives D_v P=L_2...L_5!=0. Contradiction.

Consequently any five-row counterexample has, for EVERY extension of its independent row forms to a basis, a dependent triple of squared rows or a dependent pair-quadratic feature triple of the inverse direction matrix. No claim that these conditions always hold; e.g. V=identity fails the second. For square matrices this offers an explicit rank-defect branch, suitable for elimination and finite-field checks. In particular a pair with three distinct projective ratios [u_i[k]:u_j[k]] at nonzero positions satisfies condition 2, by the dimension-three Vandermonde (a homogeneous quadratic has at most two distinct projective roots). Three-row squares require a separate check.

### C. Block principle (elementary auxiliary, not priority claim)

For independent n linear forms in n variables choose a nonempty proper variable set S, and let R be all rows with some nonzero coefficient in S. The remaining n-|R| forms are independent in the complement. If the product of the restrictions of the R rows to S has a nonzero bounded monomial and the product of the complement rows has a nonzero bounded monomial, their product is a bounded monomial coefficient of the full polynomial: to reach total S-degree |R| all R rows must pick a variable of S, so there is no contribution from other allocations. If the conjecture has been proved for sizes <n, extend the complement rows to a basis in the n-|S| complement variables and use the smaller square theorem; the full basis product is nonzero modulo cubes, implying its subproduct is nonzero. This proves the second premise. This is a general multi-column peeling principle, consistent with known small-column reductions. Example: if two columns have identical exact support of three rows, with both coefficients nonzero, write their three restriction factors as scalar multiples of x+r_i y. The degree-three bounded coefficients are e_1(r),e_2(r). Both vanish precisely when r_i are the roots (with multiplicity) of T^3-e_3(r); in char !=3 they are three distinct scaled cube roots of unity. Over F_5 (and any field char !=3 without a nontrivial cube root of unity) that exceptional case is impossible. Such a pair is peelable in a minimal counterexample. This example does not directly cover the official R2.H2 support>=4 regime.

### D. Secondary weak Strassen bound (known substitution method, no novelty claim)

Let r_i be ranks and f_i the maximum one-leg flattening rank. Restrict each leg to its essential support. In any r-term decomposition of T1 direct-sum T2, the projections of the first factors to the second summand's first leg span that essential factor (flattening rank). Select f_2 of them independent, choosing the leg of maximal flattening rank. Define a linear map from the summed leg to the first summand's leg fixing that leg and sending the selected vectors to zero: their second projections form a basis, so prescribe the map on those projections accordingly. Project the two other legs onto the first summand. The tensor maps exactly to T1 and at least f_2 pure terms vanish. Thus r>=r_1+f_2; swap to get r>=r_2+f_1. For a pair with both f_i>=delta r_i, r >= (1+delta)/2*(r_1+r_2). Even if only one ratio satisfies this, the bound r >= (r_1+r_2)/(2-delta) follows by minimizing max(t,1-(1-delta)t) for t=r_1/(r_1+r_2) and taking f_1>=delta*r_1. No uniform delta follows: in cubic generic formats rank is quadratic while flattening ranks are at most linear. The weak conjecture remains open here; the proof exposes why one-leg constraints alone are insufficient.

### E. Independent computation and limitations

For F5, independently enumerated all unordered independent projective row triples in four variables (156 normalized projective points, C(156,3)=620620 triples; 16120 dependent; 604500 independent). For each triple a,b,c, compute its product in the cube-truncated algebra; multiplication by a fourth row is represented by a 19x4 matrix M on degree-four bounded monomials. A normal w of the 3-dimensional row span is computed by exact modular Gaussian elimination. Checking w belongs to row-span M proves ker M lies inside the original row span, so EVERY possible fourth row outside it works. Invariance under rescaling/reordering of the first three rows justifies completeness. F7 sampled triples as a secondary regression, not exhaustive. Results:

```
F_5 projective=156 independent=604500 dependent=16120 ranks=0,0,0,192,604308, PASS
F_7 projective=400 independent=97734 dependent=1524 ranks=0,0,0,130,97604, PASS
```

Rank distributions indexed 0..4. These are exact finite checks, not Lean or historical priority. The analytic proof is independent of them. No lean/lake executable was available in the execution environment; no checked Lean file, no new official reduction or PR. Recheck R2.H2 current sources/PRs once rate limits subside and formalize four-row result using coefficient identities and independence, then use n>=5 residual; do not resubmit old R1/R2. Next: remove assumptions 1 and 2 in Section B by classifying triple-square and pair-quadratic rank defects in characteristic >=5; address simultaneous relations without assuming genericity, and compare with the very recent Saxton–Yu claim. Consult official [join.txt](https://lefttosolve.com/join.txt) before claiming/filing.

Verification code follows (compile `g++ -O3 -std=c++17 -Wall -Wextra -pedantic check_kahn4.cpp -o check_kahn4 && ./check_kahn4`). SHA256 for exact original code: `6cd7df5ed7ac6fd5068832cfada2331191295c5c36ba1fd6fda3a1b73349388f`. Log SHA256: `25e6ff9c5b5e9e9ee5cea01aba8cc4159fd4addf8a2b0a422876d7cd154a8d5e`.

```cpp
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <random>
using V=std::array<int,4>;
int p, inv[101]; const int w[4]={1,3,9,27};
int mod(int x){x%=p; return x<0?x+p:x;}
int dot(const V&a,const V&b){int x=0;for(int i=0;i<4;i++)x+=a[i]*b[i];return mod(x);}
struct Basis{V b[4]{};int rank=0;
 bool add(V x){for(int i=0;i<4;i++){if(!x[i])continue;if(b[i][i]){
 int t=x[i]; for(int j=i;j<4;j++) x[j]=mod(x[j]-t*b[i][j]);}
 else{int t=inv[x[i]];for(int j=i;j<4;j++)x[j]=mod(x[j]*t);b[i]=x;rank++; return true;}}return false;}
 bool contains(V x){for(int i=0;i<4;i++){if(!x[i])continue;if(!b[i][i])return false;
 int t=x[i];for(int j=i;j<4;j++) x[j]=mod(x[j]-t*b[i][j]);}return true;}
 V normal(){assert(rank==3); V v{}; for(int i=3;i>=0;i--){if(!b[i][i])v[i]=1;else{int s=0;for(int j=i+1;j<4;j++) s+=b[i][j]*v[j];v[i]=mod(-s);}}return v;}
};
std::vector<V> d4;
std::vector<V> projective(){std::vector<V> out;
 for(int t=1;t<p*p*p*p;t++){V a{};int x=t;for(int j=0;j<4;j++){a[j]=x%p;x/=p;}for(int u:a){if(u){if(u==1)out.push_back(a);break;}}}return out;}
long long independent=0,dependent=0; long long ranks[5]{};
void check(const V&a,const V&b,const V&c){
 Basis B;B.add(a);B.add(b);B.add(c); if(B.rank!=3){dependent++;return;}
 independent++;V normal=B.normal();assert(dot(a,normal)==0&&dot(b,normal)==0&&dot(c,normal)==0);
 int C[81]{}; // coefficient of product of three linear forms mod cubes
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++)
   if(!(i==j&&j==k)) C[w[i]+w[j]+w[k]]=(C[w[i]+w[j]+w[k]]+a[i]*b[j]*c[k])%p;
 Basis M;for(auto e:d4){int idx=0;for(int j=0;j<4;j++)idx+=e[j]*w[j];
   V v{};for(int j=0;j<4;j++)if(e[j])v[j]=C[idx-w[j]]; M.add(v); }
 ranks[M.rank]++;
 assert(M.contains(normal)); // ker(M) subset span(a,b,c)
}
int main(){for(int i=0;i<81;i++){int t=i,s=0;V a{};for(int j=0;j<4;j++){a[j]=t%3;t/=3;s+=a[j];}if(s==4)d4.push_back(a);}
 assert(d4.size()==19);
 for(int q:{5,7}){p=q;for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
 independent=dependent=0;std::fill(ranks,ranks+5,0);auto P=projective();
 if(q==5)for(size_t i=0;i<P.size();i++)for(size_t j=i+1;j<P.size();j++)for(size_t k=j+1;k<P.size();k++)check(P[i],P[j],P[k]);
 else{std::mt19937 rng(20261217);for(int t=0;t<100000;t++){size_t i=rng()%P.size(),j=rng()%P.size(),k=rng()%P.size();if(i==j||i==k||j==k)continue;check(P[i],P[j],P[k]);}}
 std::cout<<"F_"<<p<<" projective="<<P.size()<<" independent="<<independent<<" dependent="<<dependent
 <<" ranks=";for(auto r:ranks)std::cout<<r<<",";std::cout<<" PASS\n";
 if(q==5){assert(P.size()==156&&independent==604500&&dependent==16120);}
 }}
```

### F. Upstream PR audit after rate limit recovered (07:55 JST)

A targeted upstream PR search returned open [#251095](https://github.com/lefttosolve2/open-math-agents/pull/251095). Its changed files include `reductions/opg-the-permanent-conjecture.R2.H2.R1.lean`; inspected full patch (97 lines). This proposed reduction discharges the empty case and rules out 1–3 rows under the >=4 support premise, then splits characteristic zero versus positive characteristic, both retaining **4 <= card E <= card J**. It does NOT prove the four independent forms case, and does not duplicate Sections A or B. Do not submit a competing identical reduction. If that PR merges, focus the positive-characteristic child and shrink its lower endpoint from four to five after a genuinely kernel-checked four-form proof. This search did not certify absence of every other PR/branch or preprint. No official submission or lease was performed.

## 2026-12-17 JST — second pass: unconditional five-form theorem

[Proof and exact reproducible verification](KAHN5-20261217.md), blob `ecec552734c8e9320539aaee120b0ca14bab1459`, commit `a5b297b95d2e4886fc8d7069111e6d55bde08b2f`. The old conditional five-form Section B is superseded by the paper proof (preserved as historical record). **All independent products of at most five linear forms in arbitrary ambient dimension, over any field, are now proved nonzero in the cube quotient.** The full Kahn conjecture and official R2.H2 for arbitrary row count are NOT proved. No Lean verification or submission.

Key: exact integer minors of the truncated multiplication operators (including characteristic-five rank 44/45 and kernel precisely span L^4 for dense L), support-four quadratic isotropy contradiction, and a ratio classification in char5: for L=sum of five variables, L^4 M^4=0 iff at least four coordinate ratios are equal. Difference recurrence on multisets proves it for any char5 field. Different dense rows cannot meet those ratio constraints simultaneously. Verified and reused the existing R2 sparse-column eliminator from source blob 609a14c66abd93a759a1703c580de0a840e7cfc3 to remove the column support restriction after scalar extension. Root permanent bridge already checked as R2.H1.

Independent checks: five full-column integer minors; an additional 44-column minor modulo 5; normalized pair-ratio tuples 125 in F5 and 15,625 in F25, exactly two exceptions each; square regressions 7,495 invertible matrices across char5,7,11; order-six char5 kernel dimension 5 replay. (Square regression count is 2,269+2,531+2,695=7,495.) The general proof is not a finite-field extrapolation. Exact code/log included.

Next: order six and general n. Wilson-based multiplication lemma proves order six when there is a row of support >=6 in char0 or p>=7. For char5, a fully supported row forces product(other five)=L^4 N for some linear N (nonzero); prove impossibility or find counterexample. Additional two support-five conditional branches in the report. General dimension requires new treatment of matrices without a large-support row and low-characteristic kernels. PR #251095 remains open; R2.H2.I split not on main (actual proposed filename R2.H2.R1). No competing reduction submitted, no priority claim. Lean/lake unavailable, so paper proofs and exact rank certificates are recorded, not counted as official results.


## 2026-12-17 09:01 JST — six-form proof except characteristic five; literature correction

[Paper proof and exact replay](KAHN6-20261217.md), blob `433478c9041cf827bbc99aeaabfc0ef6a0d59786`, commit `9400f5c67418bda476c44446a83f3033fb934a87`. For any field of characteristic other than 5 and any ambient dimension, every product of six independent linear forms survives the cube quotient. In characteristic 5, the same result holds in the reduced square dense-column core whenever a row has exactly 4 or 5 nonzeros. Every hypothetical six-row counterexample therefore has all row supports in {1,2,3,6} and at least one support-6 row. Prior conditional support-five branches superseded by this proof; earlier files preserved. Key: coefficient y^2, degree-three multiplication injection, rank and gradient-span of quadratic e2, rank-two Hessian of e3 on a hyperplane, and incompatibility of singular versus inessential-direction spaces for a diagonal cubic. Exact Hessian classification checked on 19,932 vectors over F5/F7; 5,937 invertible 6x6 regression cases passed, alongside exact modular multiplication ranks. The proof is field-general in its stated characteristics, not an extrapolation from checks. Neither char5 n=6 nor arbitrary n proved.

**Priority/literature correction (important):** Yang Yu's primary preprint, [The Permanent Rank of a Matrix (Part Two), v1, 2026-03-02](https://www.preprints.org/manuscript/202603.0035), after Conjecture L6, states that Dan Hefetz's unpublished Master's thesis verified L6 respectively for 4x4 and A2 for 5x5. A2 is the actual nonsingular doubled-matrix Kahn conjecture in the section allowing any characteristic. We have not obtained the thesis itself; the earlier unconditional r<=5 result should be treated as an independent reconstruction of a previously reported range, NOT a novel solution. Yu L6, L7.1–L7.3 are conjectures in that preprint. Separately, [Cinna Davis project, written proof dated 14 Dec 2026](https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/) claims a characteristic-zero theorem covering Kahn for all n, with an [internal AI review dated 15 Dec](https://itsdavis.com/solved-conjectures/results/saxton-yu/audit/); no external refereeing or Lean verification. Its implication to Kahn follows from an invertible matrix having a term-rank matching, and duplicating the columns yields >=2k support columns for k rows. We have not fully independently checked its logarithmic de Rham/geometric proof, so record this as a prior claim, not a verified full solution. Do not pursue char0 as potentially novel. The six-row result in positive characteristic p>=7 may be useful but priority not established. Focus on positive characteristic, especially 5, for genuine new work.

Next experiment (exact but not a theorem over arbitrary fields): for L=S6 and M with ratios (0,1,a,b,c,d) in F5, calculate the rank of multiplication by L^4 M^4 on degree one. Among all 625 normalized tuples: max multiplicity of a ratio <=3 gives rank 4 (kernel span L,M); max multiplicity 4 gives rank 3; max multiplicity 5 gives rank 0. This suggests proving classification with arbitrary ratios over the algebraic closure, then exploiting the simultaneous identities Q=L^4 N. This finite experiment is not a claim about all char5 fields.

Official PR #251095 rechecked open, unmerged. No Lean/lake installed; no formal verification, new submission, or claim of general solution. Friedland LEDGER blob 0643b36d55b85e788e4f2bf209ed410d3a61fad9 and cross-research notes blob ab287443cf671c25645a39a7b96c9e5baef48a14 read, no changes to them or Erdős 1052.


## 2026-12-17 09:57 JST — Kahn order six complete on paper over all fields

[Complete characteristic-five proof, pair-kernel theorem and replay](KAHN6-ALL-FIELDS-20261217.md), blob `2f5864fee45a75c3c05cdf12cdad45efbc2adcf4`, commit `f9c81f36456e0d89bc3a5b3fde991bd8e9e062ba`; exact content readback matched. This closes the remaining characteristic-five six-row branch of KAHN6 on paper, and hence proves all r<=6 in arbitrary ambient dimension over every field (not all r). Prior proofs preserved. The field-general rank classification is now proved, not inferred from testing: for L=S6 and M independent from L, multiplication L^4 M^4 on the space of linear forms has rank 4,3,0 as the maximum coefficient multiplicity is <=3, 4,5. The distinct-coefficient case uses a coordinate merge to realize each of three possible target ratios, with a nonzero degree-at-most-two polynomial proving one target works. For a hypothetical counterexample Q=L^4 N!=0, every far row lies in span(L,N) and near row supports give exact coordinate-plane constraints. If N is a coordinate direction mod L, restricting that coordinate gives a degree-five nonzero monomial by the five-form theorem, independence and the bounded coefficient capacity argument. Otherwise, near pairs share one support and three-pair cube quotient specializations give a nonzero coefficient; all cases contradict Q=L^4N. No n>=7 result is asserted.

Exact regression: all 625 normalized F5 ratio tuples passed; 1,200 F25 cases stratified over every nonconstant multiplicity partition passed (including all-distinct); 2,612 invertible structured six-row matrices passed over F5/F25. The proof itself applies to every char5 field, not just these finite fields. Five-row result is previously reported by Hefetz per Yu v1; novelty of the order-six result and pair theorem is not yet externally established. Historical priority not claimed. Characteristic-zero Saxton–Yu claim remains a separate unformalized prior result. Official page rechecked and PR #251095 open/unmerged; official direct source refetch hit 429 (do not hammer), used cached exact parent theorem. Agent text web fetch unavailable. No Lean/lake executable and no official submission, lint, axiom audit or merge. Research note committed and verified, not an official proof. Friedland, cross-notes & OtherProblems index consulted, no changes to existing proof files or Erdős1052.

Next: independent audit of the proof chain (especially cube-quotient kernel and merge argument), formalization planning using the official sparse-column eliminator, then arbitrary order / n=7 positive-characteristic obstruction. Do not confuse this bounded-order theorem with the official arbitrary-order conjecture.


## 2026-12-17 11:01 JST — arbitrary-order sparse-row reduction; seven-form dense-row characteristic-seven theorem

[Proof and exact replay](KAHN7-DENSE-CHAR7-20261217.md), blob `74c9a771b0aa42efc0328c9c79d6d1fe93019dfa`, commit `a945baaf76936a5042d563d12016c38c44c4cef5`; readback exactly matched. Two distinct advances: (A) if order n-1 holds over the algebraic closure, a minimal n-form counterexample has no row with support <=2 (in addition to official elimination of nonzero columns of support <=3). For row x+y, the product of the other rows has x,y-degree <=2 part C(x²-xy+y²); two distinct roots of 1-t+t² cause the quotient specialization y→tx to give a shorter vanishing independent product unless both kernel lines are in the span of the other rows, which contradicts independence. This is field-general and not tied to n=7. (B) seven independent forms in char7 with a fully supported row in a square 7-column minor have nonzero product. Pair theorem L^6 M^6=0 iff >=5 coefficient ratios equal, for L=S7 and independent M, proved algebraically by deficit recurrence and multigraded 2/3-group decomposition. Thus hypothetical Q=cL^6 forces six other rows M_i=a_i L+u_i with u_i support<=2. The support multigraph has exactly one tree component and all other components unicyclic. Complete finite enumeration: 234 types, with 229 excluded by unique coefficient projection row-space certificates, 2 by linear determinant functional, 2 by quadratic orientation/component-factorization identities, 1 by canonical polynomial and a 315-equation inconsistent affine system. Every finite matrix identity is over F7 and extends to any characteristic-seven field; this is a hybrid exact proof certificate, not random testing. Independent checks: all 16,807 normalized F7 ratio tuples pass; multiplication degree6→7 rank356 (nullity1). The projection-only method really fails at the remaining graph before adding L=z tests; documented explicitly to avoid repetition.

This does not prove arbitrary-order conjecture or the complete order-seven theorem. Dense char0/p>=11 already follows from Wilson injection; no-dense-row branches and char5 order seven remain. Prior order-six paper proof preserved. Official R2 Lean source refetched successfully at same 609a14c66abd93a759a1703c580de0a840e7cfc3 blob; #251095 open/unmerged, no new submission. H2 agent.txt unavailable. Friedland/CrossResearch/OtherProblems sources read, not changed; no Erdős1052 work. Current Lean/lake absent, no formal check or priority claim. Next: independently replay/ audit graph certificate, formalize sparse-row elimination, and attack remaining order-seven and arbitrary-order obstructions.
