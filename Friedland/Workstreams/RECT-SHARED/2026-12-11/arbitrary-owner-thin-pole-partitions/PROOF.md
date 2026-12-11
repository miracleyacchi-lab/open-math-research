# Arbitrarily many owners: thin-pole partitions and new rectangular families

Mathematical partial results for RECT-H2 and RECT-H3, official definition blob e14cfa345c4ce68b585750a8d302e50e45d18b4e. No whole-target or novelty claim; not Lean-verified or submitted. Dependency: the actual-factor punctured K elimination in nonperfect-one-two-owner-and-unequal-grid/PROOF.md, commit 1bde3d6ec6c5269bcd9b156f61579056fc54afc9, section 1 (the elimination there explicitly applies to arbitrary d when n,l>=d). Perfect-H2 proof and square work unchanged.

## 1. Arbitrary-owner partition lemma
Let e=n+m,t=l+k with n,l>=d>=1, m,k>=1. Let q=n+2m total C-arm pairs and p=l+2k total A-arm pairs in A tensor B tensor C of dimensions e,3,t, with d actual full owners (shared pair labels plus their B-arms). Denote their span by W. The universal dimension upper bound is min(3et,qt+pe+d), since each shared radial pair with the B-arm increases the naive pure-arm count by at most one.

Use the actual punctured pole construction of the pinned proof, with the d holes at (alpha,beta)=(i,i), 0<=i<d. Choose nonzero x_alpha,y_alpha,S_beta,T_beta with x_i=S_i,y_i=T_i for owners, all T_beta distinct, and x_alpha!=S_beta and y_alpha!=T_beta off holes. Keep v_j!=x_alpha, u_i!=T_beta. The prescribed original factors yield a dual conormal linearly isomorphic to ker K, where
 K_(i,j),(alpha,beta)=B_i,alpha C_j,beta [-x_alpha y_alpha (v_j-S_beta)/(v_j-x_alpha)+T_beta S_beta (u_i-y_alpha)/(u_i-T_beta)].
There are mk rows and nl-d columns. This is the literal reduction on the common factors; no independently generic quotient entries.

Partition the l low columns into k disjoint sets G_j (empty allowed), set C_j,beta=1 for beta in G_j and 0 otherwise. Put L_j=sum_(beta in G_j)(n-1_{beta<d}). For each fixed j, and each fixed alpha, the functions
 f_(alpha,beta)(u)=-x_alpha y_alpha (v_j-S_beta)/(v_j-x_alpha)+T_beta S_beta (u-y_alpha)/(u-T_beta)
 over the unowned beta in G_j are linearly independent, since the pole at T_beta has nonzero residue T_beta S_beta(T_beta-y_alpha), unique to that beta. Consequently their evaluation vectors span the full dual of that function space as u varies away from the finite excluded set. One can select any number of independent evaluations up to its dimension.

To attain rank min(m,L_j) on block j, allocate this many rows i among the alpha groups, with no group allocated more rows than its number of unowned beta. Choose each selected row of B to select its assigned alpha, and choose u_i so each evaluation submatrix has its allotted rank. The separate alpha groups then give a nonzero minor of the desired size. For different j this proof may specialize B,u differently, but the resulting rank conditions are nonzero rational minors on ONE irreducible common parameter space (the owner ties merely identify variables; all other coordinates are free). Their product is nonzero; hence all block ranks hold simultaneously at some common actual factors. The C supports make the blocks disjoint in both row and column coordinates. Thus rank K=sum_j min(m,L_j) is attainable, and generic original dim W is at least
 3et-(nl-d)+sum_j min(m,L_j).
If all L_j<=m or all L_j>=m, equality holds with the universal upper bound min(3et,qt+pe+d). In particular for k=1 the exact formula holds for arbitrary d<=min(n,l), with no perfect-budget assumption. Swapping the long axes gives the corresponding m=1 result. More generally apply the partition lemma in either orientation. This proves an arbitrary-owner rank formula on an explicit domain, not an exact formula for unrestricted d,m,k.

## 2. Global rectangular H2 consequence beyond the prior one/two-owner grid gate
For any integer g>=2 set N=8g-4,e=12g-4,t=3g-1,d=3 and
 b=g e, c=N t, r=3gN.
Split the long axes into g blocks of width e and N blocks of width t; place d actual labels in each cell. Every cell has q=3N=2e-4 radial C pairs and p=3g=t+1 radial A pairs, of which d are full owners. Hence n=4,m=12g-8,l=3g-2,k=1. All local conditions hold, and
 qt+pe+d-3et=3.
By section 1 each cell fills. Each cell's actual factor parameters are an onto coordinate projection of the common supported parameter space. Thus their nonzero minors coexist, and projecting the arms to direct-sum cells yields full original tangent span.
The arithmetic is b=12g^2-4g,c=24g^2-20g+4,r=24g^2-12g. Strict H2 inequalities follow from c-b=4(3g-1)(g-1)>0, 2(b-1)-c=12g-6>0. The global budget slack is sigma=r(b+c+1)-3bc=r>0 and r<b+c+1, so r is exactly the required ceiling. Furthermore 2bc/r=2et/3 is not an integer (e=-4 mod3,t=-1 mod3), so the old r|2bc gate fails.
The previous equal-outer-width d<=2 gate fails in both orientations: for an outer dimension x with g0|gcd(r,x), n0=r/g0, alpha=g0(x+1)/(3x-r), its maximum inner width is floor(n0 floor(2alpha)/2). This bound is nondecreasing when g0 is enlarged by an integral factor h, because h floor(2alpha)<=floor(2h alpha). It is enough to use G=gcd(r,x). For x=b, G=4g, n0=6g-3, floor(2alpha)=8g-3, so maximum is (6g-3)(8g-3)//2=24g^2-21g+4<c. For x=c, G=N, n0=3g, floor(2alpha)=8g-3, maximum floor(3g(8g-3)/2)<b. (The expression for the first maximum is floor of the product/2.) Thus neither orientation can use that prior equal-outer-width one/two-owner architecture. This does not exclude other older mixed-support methods.
In particular grank_C(3,40,60)=72, and the formulas give an unbounded family.

## 3. Four-slice H3 consequence
For any integer g>=2 take d=4,n=5,e=20g-9,N=15g-8,t=4g-1 and b=g e,c=N t,r=4gN. Use a g by N supported grid with four full labels per cell. Every cell has q=4N=3e-5 total C pairs, p=4g=t+1 total A pairs. In a fixed 3D middle subspace place all four owners, all A pairs and q-e=2e-5 radial C pairs. Then n=5,m=e-5,l=t-1,k=1,d=4; the exact core budget is
 (q-e)t+pe+d=3et.
By section 1 it fills. Put the remaining e pure C pairs on the fourth middle-axis line with independent A factors, spanning the missing e*t-dimensional subspace. This gives actual local full span. The same common-factor minor product gives full global original span. Arithmetic:
 b=20g^2-9g, c=60g^2-47g+8, r=60g^2-32g,
 c-b>0, 3(b-1)-c=20g-11>0,
 sigma=r(b+c+2)-4bc=r, 0<r<b+c+2.
Hence the required generic rank is r, and 2bc/r=et/2 is not integral (e,t odd), outside the earlier r|2bc gate. No claim of full a=4 or general H3 closure. At g=2, (a,b,c,r)=(4,62,154,176).

## 4. Exact bounded witness and verification
In either global construction there is a nonzero original abc-row tangent minor of total degree at most 2abc in actual factor coordinates. Repeated one-variable root bounds give a point on {0,...,2abc} where it is nonzero, fixed before the universal target tensor. This gives the official bounded witness and the generic-rank equality by dimension counting and dominance. No new Lean compilation or official submission.
See VERIFICATION.md and arithmetic.py. The numerical checks are not the proof of the infinite families. Full history, other sufficient gates, and every older proof dependency have not been independently replayed.
