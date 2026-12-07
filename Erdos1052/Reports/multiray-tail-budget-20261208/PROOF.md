# Multi-ray exact returns force a macroscopic tail-height budget (2026-12-08 JST)

Status M/C/O: paper proof and exact integer regressions; original H2 remains OPEN. Exact assigned target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985 reread unchanged, both e parities and all original filters. Start main b25204f0a0151c5d792fb32ecc4319da2fb4cb2e, ledger e1fd6f4ef3aac6819ee10519804d9971c9eadf6c (1390468 characters). Retrieved full ledger, reviewed recent and targeted historical entries; exact target, terminal-ray-return (80e2c350a0ea03d7bf28d934763643b2cf2ced6b), transition-digit-runs (44a3389eaaf0352e2958d763347734d6e3cc3dbb), star-extensions (968b284cf2395580be8867f5cb9a5f6d75604cbb), cut-lattice-rigidity (3245695788b18defc14721edd739b4852a04edbd), prior literature audit, source pointer, workflow and verification retrieved. The inherited unit-cut chain and new-root multiplier result are not claimed new. No archive-wide independent reproof or worldwide priority claim. No fresh external theorem needed; classical Subbarao-Warren 1966 and Graham 1989 scope unchanged, prior literature audit used.

## 1. Statement and scope

Use the broader positive exact balance E, a,e>=1, finite distinct ordinary primes outside 2,5:
(2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.
Ordinary valuation one gives the disjoint complete source forests D2,D5, with row p+1=2^h 5^w prod ordinary children. Define X=e-W(D5), Y=H(D5), c=v5(2^a+1). For fixed e, D5,X,Y are intrinsic and fixed. Exact binary identities:
H(D2)=a-Y, W(D2)=X-c, F(D2)= (5^X/2^Y)/(1+2^-a).
Here F(S)=prod_(p in S)(1+1/p), H=sum h,W=sum w.

Compare two actual E at the SAME e, old exponent b and new exponent a, with D_old a proper subset of D_new, a>b. Suppose the entire induced new forest consists of r>=2 disjoint nonempty paths, all new rows pure (w=0). For each path allow its first/bottom row to consume any subset of old true roots (possibly no roots, or more than one). ALL old attachments are at the bottom: every subsequent row has exactly one ordinary child and no other multiplier than a power of 2. This includes r pure unary rays extending distinct existing roots. It does not cover distributed attachments at higher rows, branching among new vertices, or changing charge.

Let A_i be the product of consumed old roots at the bottom of path i (A_i>=1, pairwise coprime). Let C be 5^c times all unchanged true roots. Since both endpoints have same e,X and all new rows are pure, c is unchanged. Write
p_(i,0)=A_i,
p_(i,j)=2^h_(i,j) p_(i,j-1)-1 (j>=1), h>=1,
p_i=last prime of path i.
Define H_i=sum_j h_(i,j), T_i=H_i-h_(i,1), K=sum_i T_i, J=K+r.
All new labels must be genuine distinct ordinary primes; A_i need not be prime.
Then

**THEOREM: b<=5J and a<=(2^(r+2)-1)J.**

For r=2, a<=15(K+2). For genuine unary rays extending old prime roots, every T_i>=1, so r<=K and b<=10K (width-independent), a<=2K(2^(K+2)-1). With arbitrary bottom attachments at most one singleton, r<=K+1, giving b<=10K+5 and a<=(2K+1)(2^(K+3)-1). In either setting bounded K alone implies an absolute exponent bound for such transitions, even if e,X,r initially vary. At each fixed r a divergent exact transition requires K=Omega_r(a); for arbitrary r the lower bound K>=b/10 applies in the unary case. No actual transition existence asserted.

Reverse interpretation: start at an actual terminal forest with defect one. If removal of r>=2 disjoint pure unary top suffixes gives another defect-one forest, this theorem applies in the forward direction. For any such return it bounds the old and new exponents in terms of the tail charge. No bound on intermediate defects, old root sizes, first multipliers, transfer, or total vertex count is assumed.

## 2. Inherited basic constraints, and why D>1

By fixed X,Y and strict support inclusion,
F(D_new minus D_old)=(1+2^-b)/(1+2^-a)<1+2^-b.
Every new prime is >2^b. Also b>=2: b1 forces ordinary source root3 and makes the product abundance already exceed2 when e>=1.

Every pure NEW true root has h=1 (prior star-extensions proof, rederived). If a even, ord_p(2) has 2-adic valuation v2(a)+1>=2, so p=1 mod4. If a odd, quadratic reciprocity gives p=1 or3 mod8 since (2/p)=(-1/p), hence h<=2. The odd-a source already supplies3; all other ordinary vertices are1 mod3 and no ordinary row supplies3 again. The children of a new root are not3, so its pure row gives 2=2^h mod3, making h odd, hence1.
If a new component is a singleton, p_i=2 A_i-1>2^b gives C prod_(j!=i) A_j<2, hence equals1 by oddness. A second singleton would have label1, impossible. Thus for r>=2 at least one path has two or more rows. In genuine unary extensions all A_i>=3, so no singleton at all. This justifies D>1 below and the width/charge bounds stated above.

Exact endpoint identities (ordinary source factors unique):
C prod A_i=2^b+1,
C prod p_i=2^a+1,
a=b+sum H_i.
The common factor C includes exactly common ordinary true roots and identical direct 5-adic valuation, because all changed roots are consumed and all new labels exceed every old root. Thus
C=gcd(2^b+1,2^a+1)=1 or 2^g+1, g=gcd(a,b).
The usual plus-power gcd follows by the half-order of 2 modulo the odd gcd when greater than1 (both a,b are odd multiples of that half-order); converse divisibility is elementary.

Write the affine formula
p_i=2^H_i A_i-D_i,
D_i=sum_j 2^(sum_(k>j) h_(i,k)).
The exponents in D_i are distinct, largest T_i, smallest0, so
2^T_i<=D_i<2^(T_i+1).
D=prod D_i satisfies 1<D<2^J.
For each i the first new label >2^b implies
2^h_(i,1)> C prod_(j!=i) A_j,
2^H_i>2^T_i C prod_(j!=i) A_j.
These identities and the growth bound extend the prior transition-digit calculation, which considered C>1 and constant-bit runs.

## 3. Smallest total height and cofactor bound

Reindex so H_1=M=min_i H_i. Put U=2^M, B=prod_(j>=2) A_j, D_-=prod_(j>=2) D_j.
Reducing the new endpoint modulo U,
C D == (-1)^r mod U.
Since CD>1,
U<= CD+1.
If C>1, C=2^g+1, then M>g by first-growth bound. Reduction mod 2^g gives D == +/-1 mod2^g. Since 1<D<2^J, this is impossible for g>J. Thus C<=2^J+1, also true when C=1.
Consequently
U <= CD+1 <= (2^J+1)(2^J-1)+1 = 2^(2J).
In particular
**M<=2J, C B<U, and A_j<=B<2^(2J) for all j>=2.**
The first-growth bound for each j>=2 now gives H_j>b-2J. No bound on A_1 has been assumed.

## 4. The exact residual and the old exponent bound

Set G=U-C B D_1, an integer. From the old equation C B A_1=2^b+1, one obtains
C B p_1=U 2^b+G.
Writing H_-=sum_(j>=2)H_j and P=prod_(j>=2)p_j, the full new endpoint is exactly
(U 2^b+G) P = B(U 2^(b+H_-)+1).  (1)
Since P<B 2^H_-, G<=0 would give left side strictly less than B U 2^(b+H_-), impossible. Hence 0<G<U.

Reduce (1) modulo 2^min(b,H_2) (all H_j for j>=2 at least H_2). The term independent of b and those H_j is
E0=(-1)^(r-1) D_- G-B,
and 2^min(b,H_2) divides E0.
By the cofactor and intercept bounds,
|E0|<=D_- G+B<2^(3J)+2^(2J)<2^(3J+1).

If E0!=0, its valuation is <=3J, so min(b,H_2)<=3J. As H_2>b-2J, this implies b<=5J.
For even r, E0<0 automatically since B,D_-,G>0. This proves the old exponent bound for ALL even widths including r=2, independent of a,c,e,X and all first heights.

If E0=0, r is odd, necessarily >=3. In that case D_- G=B. Hence D_-|B; moreover G=U-CBD_1 and the equality imply B|D_- U, so B|D_- because B odd and U a power of2. Therefore D_-=B and G=1. This exact degeneracy is not discarded as generic: it gives
**C B p_1=2^(b+M)+1.**
Adding only path1 to the old forest yields a genuine intermediate E at b'=b+M with e,X,Y,c unchanged. To check: all rows and ordinary unique supply are inherited from the full new forest, path1 consumes exactly its assigned old roots, the displayed integer identity provides the exact binary source, and own/other charge sums change by M/0. The same D5 remains disjoint. Thus all E identities hold; the literal H2 filters need not hold for the intermediate and are not used in this theorem.

Now compare intermediate and final endpoints. Their difference is the remaining r-1 paths, still pure with bottom-only attachments; same e; r-1>=2 is even. Their parameter J'=J-(T_1+1)<J. Apply the even-width result just proved, obtaining b'=b+M<=5J'. Hence b<=5J. This covers every possible zero residual, using an exact intermediate solution rather than an assumed noncancellation. It is not necessary to assume every solution admits such a return.

## 5. Ordered heights and final exponent

Sort H_1<=...<=H_r, S_k=sum_(i<=k)H_i. For 1<=k<r, reducing the endpoint modulo 2^H_(k+1) gives divisibility of the integer
C (-1)^(r-k) prod_(i<=k)p_i prod_(j>k)D_j -1.
It is nonzero since at least one actual root prime occurs in its first product. Its absolute value is strictly less than
(2^b+1) 2^(S_k+J)+1 <2^(b+S_k+J+1),
using p_i<2^H_i A_i, C prod_(i<=k)A_i<=2^b+1, D<2^J, b>=2.
Hence
H_(k+1)<=b+J+S_k,
S_(k+1)<=2 S_k+b+J.
Start S_1=M<=2J; induction yields
S_r<=2^(r-1)2J+(2^(r-1)-1)(b+J).
Thus
a=b+S_r<=2^(r-1)(b+3J)-J<=(2^(r+2)-1)J,
as required.

## 6. What this does NOT prove

The theorem is an all-size arithmetic bound conditional only on the stated transition shape, not an assertion of bounded tails. It improves on finite-anchor bounded-edit estimates in that neither endpoint is fixed: for each fixed width r, the total post-first height is forced to be linear in the larger endpoint exponent. For arbitrary width the old exponent is still bounded linearly by J. The proof includes the possible exact cancellation of the constant term via an intermediate exact return; it does not assume that such a cancellation is absent. It also permits multiple/empty old-root attachments at bottoms. Existing low-residual cut-lattice theorem already shows unit cuts are an inclusion chain, which is not a new contribution here.

However, arbitrary H2 candidates might admit no nonempty exact return, or have large tails, branching, higher old-root attachments, or unbounded transfer. No absolute bound on K for actual transitions, no reduction covering every H2 candidate, no new uniform X/e/a bound and no H2 solution or percentage increase. The single-ray case r=1 is distinct and excluded from this theorem: its fixed cofactor can admit an arithmetic return word independent of the size of the old moving prime, subject to the prior modular conditions. No worldwide novelty claim.

## 7. Executed regressions and publication

Exact V8 BigInt audit executed twice, identical outputs: 1204 synthetic source profiles, 2412 affine paths, 51 cofactor-congruence triggers, 841 plus-power gcd identities, 1204 eliminated identities and constant-gap congruences, 2412 protected-prefix congruences, 4 explicitly constructed zero-constant arithmetic controls, 1225 closed height recurrences, and 3 genuine exact E balances (a,e)=(2,1),(6,1),(18,4), all outside H2. In these controls 7 actual pure-unary top cut states, 1 multi-ray cut (a18,e4,b16,delta6949), ZERO actual multi-ray returns. Synthetic profiles/zero-constant examples do NOT assert primality or actual full E at both endpoints. Some source profiles are not ordinary-admissible. Finite tests support identities only; theorem proved symbolically. Audit commit 3e640613877b882d5494b9b3b35c0ce67f5d5c8c blob b9ab3769d0dcbbf996ec4d515ad27355c42af7ea, output commit 0c3dd2b3e019ec97af55049667f288bd743130d0 blob 2a405695afa24a50353b606df7ebc2f79cf361a9, exact immutable readbacks. No new Lean/kernel or official checker run. No old-repo, submission, assignment, lease or automation changes.
