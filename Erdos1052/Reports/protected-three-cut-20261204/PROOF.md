# Erdős 1052 — protected-three cumulative cuts, exact path-union valuations, and bounded-core exposure

2026-12-04 JST. M = mathematical proof; C = executed exact finite arithmetic regressions; P = arithmetic-only Lean helpers pending verification; O = original H2 remains OPEN.

## 1. Domain and provenance

Use the exact FiveSupport identity E
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where a,e>=1, and P is a finite set of distinct ordinary primes other than 2,5. Ordinary valuation one implies unique incoming supply and disjoint complete downward rooted forests D2,D5. At each ordinary vertex p_v,
p_v+1=2^h_v 5^w_v prod_child p_c,
h_v>=1,w_v>=0. For any ordinary forest S let F(S)=prod_(p in S)(1+1/p). Write alpha=log_2 5, X=v5(2^a+1)+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h. Exact cancellation gives 2^Y<5^X<2^(Y+1), X>=1 and F(P)<2.

Starting ledger c637b9b97a0e3498a4fdfa02b15c93e3408fdd61 (2175 lines), LEDGER_SOURCE 2af18641bc79b67323f67bc34727402349b5560e, VERIFICATION bcec3ec0a1c0ed584594f683baf2ca583a594cfb, active root 704a6fffe334b68602419a981b9dc2678f01cbb5, exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 retrieved. Original target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2; goal absolute uniform upper bound on a, not merely a bound on one local parameter. Reviewed latest dyadic-padding, mandatory-internal-child, unit-core-frontier, dyadic-root-product, mixed-star-frontier, long-tail-frontier, previous cumulative-charge-frontier (df4d6e628a7869b2fc99d17b04299f91d382373e), signed-truncation-frontier (01831429b1832bcff0fbd804354058c9438c5293), and earlier internal-anchor/transfer records. This is a targeted review, not a line-by-line reproof of all archives. Public problem https://www.erdosproblems.com/1052 and https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean checked open. The signed truncation and cumulative-divisibility arguments are inherited. New steps: charge only terminal negative visible paths rather than every cut vertex; retain the actual 3 correction; exact multiaffine path-union valuations; all-parity odd-quotient binary packet ranks; explicit low-cumulative-core count bound at the unique 3-supplier. No external analytic theorem or literature-wide priority claim.

## 2. Refined signed cut norm

For an arbitrary complete finite ordinary forest choose any antichain A of cut vertices, c=|A|. Hidden U is the union of their complete subtrees INCLUDING the cuts; V is its complement. Put z_v=-1 on the cuts, and evaluate at each visible vertex
z_v=2^h_v 5^w_v prod_child z_j - 1.
All evaluated labels are nonzero odd integers. Let R be the product of the truncated root labels. Write H_V=sum_V h, W_V=sum_V w, H_U=sum_U h, W_U=sum_U w (source direct factors are not included here).

Define nu as the number of negative visible vertices which have NO negative visible child. This includes neither a cut vertex itself nor an unexposed descendant. At every negative visible vertex select one negative visible child if available, otherwise a negative cut child. Such a child exists because the sign of z_v is the sign of its child product: subtracting 1 from a nonzero even integer preserves its sign. Unique parentage gives vertex-disjoint negative paths terminating at distinct cut vertices. There are exactly nu paths (including all their negative visible vertices). Consequently
nu<=c, nu<=#negative visible vertices, and nu<=#distinct visible parents of cuts.
In particular cuts at true roots do not consume a path charge; several cut siblings need not consume multiple charges.

Multiplicative cancellation gives |R| as the product of all visible multipliers times correction factors |z_v|/(|z_v|+1) at positive vertices and |z_v|/(|z_v|-1) at negative vertices. On any selected negative path, starting from magnitude1 at its cut, magnitudes satisfy x_j>=2 x_(j-1)+1, hence x_j>=2^(j+1)-1. The correction product is at most
prod_(j=1)^l (2^(j+1)-1)/(2^(j+1)-2)=(2^(l+1)-1)/2^l<2.
Positive corrections are <=1. Therefore
**|R|<=2^(H_V+nu) 5^W_V.**                                      (N)
This refines the inherited c-cost. Also sign(R)=(-1)^c.

If the genuine ordinary prime 3 is visible, it is an actual leaf (h=2,w=0), so its correction is exactly3/4. Retaining it gives
**|R|<=(3/4) 2^(H_V+nu) 5^W_V, and |R|>1.**                    (N3)
For the second statement, a visible value of -1 is impossible. If all root magnitudes were1, each visible root would be +1, hence multiplier2 and all child magnitudes1. Repeating this argument descends to every visible vertex, contradicting the visible label3. Cut roots of value -1 do not invalidate this argument.

This proof requires no depth, width, number of roots, or label-size bound. It also holds for synthetic positive odd row labels, when they have the stated row identities; such models are not actual prime forests.

## 3. Exact multiaffine path-union valuation

For a cut vertex v set t_v=sum_(root-to-v path, INCLUDING v) h. Introduce variables x_i at cuts i by replacing the cut value -1 with x_i-1, using the same recurrence at visible nodes. The truncated root product is an integer multiaffine polynomial
P(x)=R+sum_(nonempty S subset A) a_S prod_(i in S) x_i.

For any nonempty S, let Anc(S) be the union of STRICT ancestors of all selected cuts. Then
**a_S !=0 and v2(a_S)=sum_(v in Anc(S)) h_v.**                  (V1)
Proof by induction: in a visible vertex, the variables of distinct children are disjoint, so a nonconstant monomial coefficient is its multiplier times the unique corresponding product of child coefficients (with constant coefficients for unselected children). All constant coefficients are odd and nonzero. Subtracting 1 only alters the constant coefficient. Multiply over the roots, again with disjoint supports. Thus each strict ancestor is paid exactly once, even when several chosen cuts have the same ancestor.

Evaluate at the actual x_i=p_i+1. Every nonempty monomial has EXACT dyadic valuation
**v2(a_S prod_(i in S)(p_i+1))=sum_(v in union of root-to-i paths,i in S) h_v.** (V2)
Let P0 be the actual ordinary root product. This proves the inherited P0=R mod2^T whenever t_i>=T for every cut. It additionally gives:
- For nonempty A, d=min_i t_i, m=#{i:t_i=d}, one has P0-R=2^d m mod2^(d+1). In particular m odd forces v2(P0-R)=d; m even gives divisibility by2^(d+1), including possible zero difference.
- For at least two cuts, define D2cut=min_(i!=j)(t_i+t_j-t_lca(i,j)), where t_lca=0 for different root trees. Every term of degree>=2 has valuation>=D2cut. Hence P0-R=sum_i a_{i}(p_i+1) mod2^D2cut. This is the exact first-order precision determined by the actual pair path unions, not merely by a common own-height cutoff.

The reason degree>=2 terms cannot affect the minimum d bit is that incomparable cuts contribute at least one additional positive dyadic unit beyond any one of their paths. For the five-base use only cumulative divisibility (with w in place of h); truncated odd values need not be 5-units, so no exact five-adic analogue of (V1) is claimed.

## 4. Binary packet theorem for ALL parities

Assume exact E and 8 does not divide e, as in H2. For ANY n|a with a/n odd, Q=2^n+1 is a genuine divisor of the binary source. Let b=v5(Q), and let S be the complete disjoint forest of its ordinary roots. Write H=sum_S h, W=b+sum_S w. Then
Q F(S)=2^H 5^W.
The five-source contains the base closure of 5^d+1 with d=1,2,4 according to v2(e): {3}, {13,7}, or {313,157,79}. Their abundances are respectively4/3,16/13,320/313. Thus F(S)<=F(D2)<313/160 from the exact full abundance product. For n>=7,
2^n < Q F(S) <2^(n+1)
since (313/160)(1+2^-7)<2. In particular W>=1 and
**n=H+floor(alpha W).**                                          (B0)

Choose any cut antichain with all cumulative dyadic heights t_i>=T, T<=n. Use T>=4 if b=0 and T>=7 if b>0.
If b=0 and n odd, the prime3 is a true root of Q, at cumulative height2. If b=0 and n even, necessarily 4|n. Q=2 mod3; all ordinary roots have h=1 because the order of 2 modulo each root has dyadic valuation at least2. Exactly one root is 2 mod3 by unique supply at3; it supplies the actual leaf3, at cumulative height3. In both cases T>=4 ensures3 is visible. If b>0, multiplying the truncated product by 5^b ensures it cannot equal1. In all cases R'=5^b R is nondegenerate and congruent to1 mod2^T.

Set eps=sign(R')=(-1)^c. Let mu be the least positive integer j for which 1+eps*j*2^T is divisible by5^b (mu=1 if b=0). Then |R'|>=mu*2^T+eps. From (N),(N3), with kappa=3/4 for b=0 and1 for b>0, and W_U=sum hidden ordinary w,
(mu*2^T+eps) 2^(H_U-nu) 5^W_U <= kappa Q F(S).                 (B1)
Note H_U>=c>=nu. This exact weighted budget is valid for arbitrary branching and arbitrary cut shapes, with the direct source-five charge retained on the visible side.

Divide by2^(n+T-n)=2^T and compare the real normalized constants. For b=0, kappa F(S)<3/2 and (1+2^-n)/(1-2^-T)<=17/15, giving ratio<2. For b>0,T>=7,
(313/160)(1+2^-n)/(1-2^-T) <=313*129/(160*127)<2.
Consequently T+H_U-nu+alpha W_U<n+1, proving the exact integer bound
**T+H_U-nu+floor(alpha W_U)<=n.**                               (B2)
If b>0 and mu>=2, then (313/160)(1+2^-n)/(2-2^-T)<=313*129/(160*255)<1; the same proof gives the strictly stronger bound <=n-1. In particular mu>=2 for odd T with b>0 (neither +1 nor -1 can make 1+eps*2^T divisible by5 for odd T). No special assumptions on the odd part of n, number of vertices, or X. For small n<7 the local nondegenerate norm is valid as stated, but (B0) and the following rank corollaries are used only at n>=7.

### 4.1 All high dyadic ranks, and an off-path charge inequality

Order all ordinary heights of S as h_1>=...>=h_N, carrying their respective w_i. If T=h_r is above the applicable cutoff (4 or7), choose first vertices with h>=T down each root path. All vertices with h>=T are hidden, so H_U-nu>=sum_(i=1)^r(h_i-1), W_U>=sum_(i=1)^r w_i. Thus
**h_r+sum_(i=1)^r(h_i-1)+floor(alpha sum_(i=1)^r w_i)<=n.**       (B3)
In particular h_r<=max(T0-1,1+floor((n-1)/(r+1))), T0=4 if b=0,7 otherwise. For b>0 and qualifying odd h_r use n-1 in (B3). This is the complete-source-packet, cumulative-cut counterpart of the earlier signed-half rank bounds; it avoids the unit-product exception by retaining3 or5. Taking all n dividing a with odd cofactor supplies simultaneous rank restrictions on every such actual subsource.

For a SINGLE cut v with t_v above cutoff, write H_I for the total h of vertices incomparable to v within S, and W_U for the actual subtree five charge at v. Substitute t_v+H_U=H+h_v-H_I in (B2), and (B0), to get
**h_v<=H_I+nu+floor(alpha W)-floor(alpha W_U)<=H_I+1+ceil(alpha(W-W_U)).** (B4)
Thus on any selected ancestor chain, the dyadic height of a qualifying row is controlled by the off-chain own charge and the five charge outside its subtree. This does not bound the length of the chain or its off-chain charge.

## 5. The unique 3-supplier: an explicit low-cumulative-core bound

Assume a=2^k u with u odd,k>=3. The genuine base packet Q_b=2^(2^k)+1 divides 2^a+1 and is 2 mod3. Exact supply implies its unique ordinary root p0=2 mod3 is the actual parent of leaf3. Since ord_p0(2)=2^(k+1), p0=1 mod8; the supplementary quadratic reciprocity law gives (2/p0)=1, so the order divides (p0-1)/2. Thus
p0=1 mod2^K, K=k+2, h_(p0)=1.                                 (P0)

Take ANY ancestor-closed visible core V in p0's tree containing p0 and3 (no condition on other degrees or hidden depths). Cuts are all children just outside V. Write H_V,W_V,nu as before. If all cut cumulative heights t_i>=T, 4<=T<=K, the truncated root z has z=1 mod2^T, z=-1 mod3, and z+1 divisible by6*5^w0, where w0 is the actual root five charge. Let eps=sign(z), and mu0 be the least positive j satisfying 1+eps*j*2^(T-1)=0 mod (3*5^w0). Then
**4(mu0*2^T+eps)<=3*2^(H_V+nu)5^W_V.**                         (P1)
This follows by writing z=1+eps*j2^T, applying the direct row congruence to (z+1)/2, and using (N3). In particular at T=K,
H_V+nu+alpha W_V>K.
Neither the number of hidden children nor their sizes are charged separately; only their effect on negative visible paths enters nu.

### 5.1 Constructive exposure lemma

Let W0 be the total actual five charge of p0's complete tree, y0=floor(alpha W0), and N_K the number of its vertices with cumulative dyadic height t_v<K. Then the unconditional necessary inequality
**K <= (y0+4) 2^(N_K-2)**                                       (P2)
holds. In particular N_K>=2+max(0,ceil(log2(K/(y0+4)))).
Here K=k+2 and W0<=X, with no bound assumed on either.

Proof: start visible V={p0,3}, H_V=3 and m=|V|=2. For ANY intermediate ancestor-closed V containing these two vertices, its truncated root z is -1 mod3 and hence z!=1. Since H_V>=3, (N3) implies
|z-1| <= (3/4)2^(H_V+nu)5^W_V+1 <= 2^(H_V+nu)5^W_V.
Thus d=v2(z-1)<=H_V+nu+floor(alpha W_V)<=H_V+m-1+y0=:G(V).
Here nu<=m-1 because leaf3 is positive. Suppose K>G(V). The frontier is nonempty, since otherwise z=p0 contradicts K>d. Some frontier cut has t_i<=d: otherwise cumulative divisibility would give p0=z mod2^(d+1), contradicting p0=1 mod2^K and exact valuation d. Choose a minimum-t cut vertex v; then t_v<=G(V)<K. Add just this actual vertex to V, retaining all other frontier cuts. Since v is not root, h_v<=t_v-1<=G(V)-1. With m'=m+1,
H_new<=2 H_V+m+y0-2,
G(V_new)=H_new+(m+1)+y0-1<=2 G(V).
Initially G= y0+4. Inductively we can extend a core of size m whenever K>(y0+4)2^(m-2), and the newly exposed cumulative height is at most that displayed threshold. Every exposed vertex has t<K. If K>(y0+4)2^(N_K-2), extension would give N_K+1 distinct vertices with t<K, impossible. This proves (P2).

This argument derives the next finite exposure scale; it does not assume a bound on degree or height. It works for arbitrary heterogeneous branches, mixed vertices, and arbitrarily many hidden children. For bounded X and k escaping, N_K necessarily grows at least logarithmically in k; a fixed bounded low-cumulative core cannot hide all additional mass in increasingly high subtrees. In particular, if a whole class has W0<=X0 and N_K<=M0, then
k <= (floor(alpha X0)+4) 2^(M0-2)-2.
If its odd part is also bounded, this yields an absolute a cap in that class. Neither bound on W0, N_K nor the odd part is established uniformly. This does not rule out growing cores, even with bounded transfer. It is not a proof of original H2.

### 5.2 A direct child constraint without a star or depth hypothesis

Start V={p0,3}. Then every other immediate child is cut, and the truncated root is exactly eps*6*5^w0-1. If K>v2(eps*6*5^w0-2), there must be another immediate child with cumulative height <=that valuation, by the proof of (P2). Hence its own h is at most v2(eps*6*5^w0-2)-1. The sign eps here is the parity of the number of other immediate children. This is an actual bound independent of how many descendants each child has. It does not bound the label of a nonleaf child. For w0=0 the two valuations are2 and3 respectively; since a genuine pure ordinary nonroot label other than3 has h odd (its successor multiplier and ordinary children are1 mod3 except the unique supplier), the new child in a pure root row must have h=1 unless a separate mixed charge intervenes. More precisely: when w0=0, eps=+1 gives h<=1, eps=-1 gives h<=2; in the eps=-1 case h=2 requires positive odd w at that child because its own multiplier has h+w odd. This local observation does not assume all its descendants pure.

## 6. Sharpened five-source saturation restriction

Use full D5, H=sum h,W=sum w=e-X, and 2^H<5^X. For cuts at cumulative FIVE heights >=T (1<=T<=e), inherited congruence 2R=1 mod5^T gives
2R=1+j5^T, j=1 mod4.
If c even, R positive and |2R|>=5^T+1; if c odd, R negative and |2R|>=3*5^T-1. The refined (N) yields
|2R| 2^(H_U-nu)5^W_U <=2^(1+H)5^W<2*5^e.
Thus T+W_U<=e as before, but equality now requires c even and H_U=nu. For a nonempty cut, since H_U>=c>=nu, equality forces H_U=c=nu, all hidden subtrees are single cut leaves h=1, their actual w are positive even and distinct (primality of 2*5^w-1 excludes odd positive w). Moreover every cut must be selected by a distinct terminal negative visible parent, since nu=c. Consequently:
**Saturation is impossible if any cut is a true root, if any two cuts have the same parent, if any hidden vertex uses extra dyadic charge, or if c is odd.**
In all these cases T+W_U<=e-1. This strictly strengthens the previously recorded saturation restriction which charged c rather than nu. It does not change the known general exponential-in-X upper bound into an absolute cap.

## 7. Executed controls and formal status

Primary exact JavaScript BigInt audit.mjs, commit 66a720d7bbff8d7bf9ea7acab8886c6c73a1b2e0, blob 0d1ea36eb3e9612bd214f112c93c997092b6b92c, verification.json commit f1f7486032e5b7039ac1bf59e07bbe43055e841c, blob 1364658366917b06014076700dcef3e7a4abb69f. Two actual identical runs:700 synthetic forests,2939 cuts and refined norms,1385 protected-three cuts,1678 instances nu<c,2939 full multiaffine expansions/evaluation checks,11644 coefficient valuations,2325 minimum parity checks (203 even minima),1260 pair-precision checks,5 accepted local binary sources (21 rejected),32 local binary cuts and integer budgets (24 strict),100 high-precision synthetic protected roots/local lattice checks,3 local five-source closures and7 five-budget checks,3 constants. The primary local source sample produced zero qualifying rank-threshold cases; no claim of an actual local rank witness. Some local sources need not extend to any exact E balance.

Secondary core_audit.mjs, commit 04d9f2889361b2b989cc59fd1b37380d0e52550a, blob 7b65692a836a0b8fed05937e95cc8443fef75ede; core_verification.json commit 397d5b4f59aa12fe69942bdc1106111821a28d6e, blob 87a7ee5656387f1639f9fff2faa0c9fbbb7afb87. Two actual identical runs:56 constructed high-precision zero-five integer trees,700 random protected-three trees (160 precision>=4),216 low-core cardinality checks,813 actual synthetic exposure steps,1892 frontier congruences,1029 visible-height bounds,1945 arbitrary-core checks,67 size-two-core controls,11180 abstract rank implications,149 strict signed-lattice constant controls. These integer tree models have exact local row identities and required protected root congruences, but do not impose prime labels or actual source factorization. exactLocalCuts=0 in this secondary audit. All four scripts/results read back at the listed blobs. No finite regression is a proof of the universal theorem; the symbolic arguments are above. No new full H2 solutions.

Reproduce:
node audit.mjs > /tmp/protected-three.json
cmp verification.json /tmp/protected-three.json
node core_audit.mjs > /tmp/protected-core.json
cmp core_verification.json /tmp/protected-core.json

Three arithmetic-only Lean helper candidates: ResearchVerification/Erdos1052/ProtectedThreeCutArithmetic.lean, commit 2d00048dbc89147db4339f32f0c642622de0dfe2, readback blob 6d042da4d8697a13f7eadcf4c24e0010e645c2a7. Active import b0ce6bf3bb28ac7888d63b0a8231a2207bf73768, root blob 9d803dd5152cf9d7d073e442c0d6d8b460639c01. No new kernel acceptance before exact CI evidence; these candidates formalize only elementary arithmetic, not the forest proof. Previous DyadicPaddingArithmetic exact run47345220179 at 41e1e9d63cafca536b2e60625450013f604902ec independently queried completed success; this is previous verification only.

O. Original H2/#1052 remain OPEN. Actual low-cumulative core size and X may both grow. Neither uniform bound on k (let alone a), nor on depth, root count, all prime labels, or e has been proved. No claimed progress percentage or official checker/submission, assignment/lease/beat/note change. Only new shared research repository used for writes.
