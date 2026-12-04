# Erdős 1052 — independent root-local exponent compression and high-charge mass concentration

2026-12-04 JST. M: mathematical derivation, C: executed integer checks, O: original H2 OPEN. No absolute exponent or transfer bound assumed.

## 1. Domain and provenance

Exact H2 unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, saved type at ../../Research/legacy/phase9/target_H2.txt (blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623). Work in the exact FiveSupport equation
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
P finite distinct primes other than 2,5, a,e>=1. Unique ordinary supply gives disjoint complete descending source trees. Write h_p=v2(p+1), w_p=v5(p+1); D2,D5 are the two forests. Put c=v5(2^a+1), X=c+sum_D2 w=e-sum_D5 w>=1, Y=sum_D5 h=a-sum_D2 h. Exact cancellation gives 2^Y<5^X<2^(Y+1). Inherited c<=2. Ordinary source root products are R2=(2^a+1)/5^c and R5=(5^e+1)/2.

Start ledger f903090ff2bb33882718c562f7917952f31bd3a1 (1873 lines), source pointer 2af18641bc79b67323f67bc34727402349b5560e, verification instructions bcec3ec0a1c0ed584594f683baf2ca583a594cfb. Read cumulative-charge-frontier (ce87287bfd46a20ea4c0a801fb0faae7508406db), leaf-budget-root-mass (11de0a333522d65c72df29d9aca88810720502ed), simultaneous-compression original (786ea026d8143d09b99da5fd7a008661866e3fba), entropy-packet and relevant joint/charge/width ledger records. The previous simultaneous-compression theorem uses ONE common q and has M=(32t(K+1))^K with K total marked vertices; its polynomial and resultant mechanism is inherited, not counted as new. This work allows independent q per actual root tree, and uses the summed marked-degree budget to pay M^2 only ONCE rather than once per root or mark. Prior affine one-mark-per-tree estimate may give better constants for k=1. No comprehensive archival reproof or literature-wide priority claim. Public Erdős #1052 and Formal Conjectures 1052.lean still mark the problem open (web lookup this turn). Subbarao–Warren 1966 and Graham 1989 background as in previous ledger; no new external analytic theorem used.

## 2. General localized compression theorem (both sources and arbitrary collections)

Take beta=2 or5, gamma=7-beta, and any nonempty collection of disjoint complete ordinary-prime trees whose roots p_i divide beta^n+1. At every vertex v write
p_v+1=beta^(b_v) gamma^(d_v) prod_child p_q
with b_v,d_v nonnegative integers and b_v+d_v>=1. Assume sum b_v<=n (actual source budget). For beta=2 use b=h,d=w; for beta=5 use b=w,d=h. Mark ANY subset of vertices in each tree. Let N_i be its vertex count, k_i its mark count, m_i=sum b_v over marks, and
B_i=N_i+sum_unmarked b_v+kappa sum_all d_v,
kappa=3 for beta=2 and 1 for beta=5.
Put B=sum B_i, K=sum k_i, k=max k_i. No bound assumed on any of these quantities. For integer t>=1 set Q=4t max(1,K), M=Q^k.

**If n>=16t max(M B,M^2), then log_beta(prod_i p_i)<=15n/(32t).**        (A)
In particular, a collection with log_beta(prod p_i)>=n/(2t) satisfies
**n<16t max(M B,M^2).**                                                     (B)

This replaces the exponential dependence on total mark count K in the earlier common-scale theorem by dependence on max local count k, while Q remains linear in K. No equal or commensurable exponents assumed. Roots and unmarked vertices can be arbitrarily numerous. A collection with no roots has log mass 0; treat separately.

### 2.1 Independent simultaneous approximations

For each i use pigeonhole on the k_i fractional coordinates (s b_v/n) in Q^(k_i) boxes. There are integers
1<=q_i<=Q^(k_i)<=M, j_v>=0, |q_i b_v/n-j_v|<1/Q
for all its marks. If k_i=0 choose q_i=1 with no marked coordinates. At unmarked vertices j_v=0. Write n=q_i u_i+r_i, 0<=r_i<q_i, and delta_v=b_v-j_v u_i. For marks:
|delta_v|<=n/(q_i Q)+j_v
since q_i delta_v=q_i b_v-nj_v+j_v r_i. Signed offsets are required. At unmarked vertices delta=b. Let D_i=sum j_v. Then
D_i<=q_i m_i/n+k_i/Q.
The crucial NEW total-degree budget is
sum_i q_i D_i <= sum_i q_i^2 m_i/n + sum_i q_i k_i/Q
                 <= M^2+MK/Q <= (5/4) M^2,                  (1)
because sum m_i<=n and K/Q<=1/(4t). Thus different q_i do not cause a factor equal to the number of trees in the quadratic overhead.

### 2.2 Integer polynomial construction

In tree i recursively define rational polynomials
f_v(Z)=beta^delta_v gamma^d_v Z^j_v prod_child f_q(Z)-1.
At Z=beta^u_i the value is the actual prime p_v. Every nonconstant f_v has positive leading coefficient and a positive real root: if j_v>0 its value at zero is -1; otherwise a positive root of a nonconstant child makes the value -1; in both cases the value tends to +infinity. Constant subtrees evaluate to actual positive labels, so no leading-degree cancellation. The root degree is D_i.

Let E_v=sum max(0,-delta) over the subtree, P_v=beta^E_v f_v. All P_v integral, as the recurrence is exactly
P_v=beta^max(delta_v,0) gamma^d_v Z^j_v prod_child P_q-beta^E_v.
With L_v=sum_subtree (1+|delta|+kappa d), one has ||P_v||_1<=beta^L_v by induction: both the multiplicative term's norm and the constant subtraction are bounded by beta^(L_v-1), and beta>=2. This argument also works when delta is negative. For the root write E_i,L_i,P_i. Then P_i(beta^u_i)=beta^E_i p_i, E_i<=L_i, and
L_i<=B_i+k_i n/(q_i Q)+D_i.
Consequently, under the threshold in (A),
sum q_i L_i <= MB+Kn/Q+sum q_i D_i
             <= (1/16+1/4+5/64)n/t =25n/(64t).              (2)
In particular each L_i<=25n/(64t q_i). Because n/q_i>=16tM>=16, u_i=floor(n/q_i)>=L_i+3. No common scale is required.

### 2.3 Prime values and nonzero resultants

For D_i>0, every complex root of P_i has modulus <=1+beta^L_i by the elementary Cauchy bound. A nonconstant integer factor has at beta^u_i absolute value >beta^E_i, since its leading coefficient has absolute value at least1 and every distance to a complex root is >=beta^u_i-1-beta^L_i>beta^E_i. If two nonconstant integer factors existed, their values multiply to beta^E_i p_i; at least one does not contain the prime p_i and has absolute value <=beta^E_i, impossible. Gauss's lemma gives irreducibility over Q up to content.

Set T_i(Z)=beta^r_i Z^q_i+1, positive for positive real Z. Since P_i has a positive root and is irreducible up to content, Res(P_i,T_i)!=0. Both vanish mod p_i at beta^u_i, so p_i divides this nonzero integer resultant. Hadamard on the Sylvester matrix gives
log_beta p_i <= q_i L_i + D_i(r_i+1) <= q_i L_i+q_i D_i.
For D_i=0, use p_i<=beta^L_i, also bounded by this expression. Sum and apply (1),(2):
log_beta prod p_i <= MB+Kn/Q+2 sum q_iD_i
                   <= (1/16+1/4+10/64)n/t=15n/(32t).
This proves (A) and (B). No theorem about irrational powers or prime factors of generic polynomials is assumed; actual prime-value irreducibility is needed, and the source-divisor hypothesis is essential.

## 3. Consequences for the actual five-source and a growing local mark count

Take beta=5, n=e, mark precisely all positive w vertices in D5. The cost B_i=N_i+sum h in that tree, so B<=2Y since each h>=1. K<=Y<3X. For the whole source, if e>=16 then log_5 R5>e-1>=e/2; if e<16 the threshold bound is automatic. By (B) with t=1:
**e<16 max(2Y(4 max(1,K))^k,(4 max(1,K))^(2k)).**
If K=0, e=X exactly. For K>0, k>=1, use Y<3X and 4K<12X to obtain
**e<16 (12X)^(2k).**                                         (3)
Here k is the ACTUAL maximum positive-charge count in any one source-root tree, not the total K or the charged width. This gives a polynomial cap when k is fixed even if the number of root trees grows with X. It does not require bounded X or a fixed total mark count. For k=1 the earlier aggregate-affine bound can be stronger: B_affine<=r+Y, r<=Y, and e<16r B_affine for e>=64, giving e<32Y^2 or the small case; not a new result.

The theorem gives an unconditional quantitative concentration NECESSITY without assuming k is bounded. For any integer k0>=1, take the collection of all actual D5 trees with <=k0 positive-charge sites. For an empty collection its mass is0. Otherwise its B<=2Y<6X, K<=Y<3X, local M<= (12X)^k0 (also when K=0). Thus if
**e>=16 (12X)^(2k0),**
its log_5 root mass is <=15e/32, by (A) with t=1. The complementary trees, each with >=k0+1 positive sites, have root log mass >17e/32-1>=e/2. There are at most floor(Y/(k0+1)) of them. Exact cancellation per tree gives log_5 p_i<=sum_tree w+log_5(2) sum_tree h; as Y log_5 2<X, the actual w total in complementary trees is >17e/32-1-X>=e/2, the last step following from e>=32(X+1) automatically implied by the displayed threshold. Hence:
**Whenever e>=16(12X)^(2k0), more than half of BOTH five-source logarithmic root mass and ordinary five-charge must lie in the trees with at least k0+1 positive sites.**
This is stronger than simply requiring a large total K or a broad antichain. For each actual e,X one may choose the largest k0 meeting the numerical threshold, not a prior upper bound. Equivalently maximum local k>log(e/16)/(2 log(12X)) if K>0. Any sequence with log e/log(12X)->infinity must place positive fractions of mass and charge in trees with unbounded local charge count; spreading one or a few positive vertices across arbitrarily many separate trees cannot realize that regime.

## 4. Companion binary-source consequence with the same transfer

Choose arbitrary marks on the actual D2; let K2 be total mark count, k2 maximum in one tree, A2=sum unmarked h. Since h>=1, N2<=K2+A2. The general cost satisfies B2<=K2+2A2+3X, using sum_D2 w=X-c<=X. For a>=16 the root product R2>2^(a-5)>=2^(a/2); small a is automatic. Therefore
**a<16 max((4 max(1,K2))^k2 (K2+2A2+3X),(4 max(1,K2))^(2k2)).**       (4)
The actual mark count may grow and can be independent per tree; no uniform bound inserted. For any cutoff k0>=1 apply (A) to trees with <=k0 selected marks, with the SAME upper total B2,K2. If a reaches the right-side threshold of (4) with k2 replaced by k0, their log_2 root mass is <=15a/32. Complement mass >17a/32-5, and its total h>17a/32-5-X log2 5. Thus for a>=160 at least half the log root mass is in trees with >k0 selected marks; for a>=32(5+X log2 5) at least half the dyadic height is there too. This combines with the five-side conclusion using the ACTUAL common transfer X. It still does not supply an upper bound on X or rule out simultaneous large local counts and residuals.

For example, if there is a fixed k2 and actual selections with K2=O(a^delta) and K2+2A2+3X=O(a^theta), then (4) gives finiteness whenever k2*delta+theta<1 and 2k2*delta<1. These are explicitly conditional, not hypotheses proved for H2. They improve the earlier fixed-global-mark-count approach in the permitted regimes. The bounded-X diffuse-height regime remains.

## 5. Executed checks and limitations

[audit.mjs](audit.mjs), commit d0779c3569ad32fa314c237bf3ab5e989c00b703, readback blob 9ed8338e03a569af86b385799fc1a01265297667. [verification.json](verification.json), commit 18c07fb7460f9fd64df9091446a8d7695e6afa5b, readback blob c92f4a68f369ca0e722a51afb480e490817c08f3. Two actual executions identical; 550 synthetic forests,1681 local approximations (221 forests with different q_i),5 negative offsets,4291 polynomial evaluations and norms each,1681 degrees,2637 strict approximation checks,2500 abstract integer budget profiles,12690 Cauchy scale controls,6 locally admissible small source forests,8 source divisibility checks,6 nonconstant nonzero exact resultants,1 additional large-scale linear prime-source divisor witness 31249=2*5^6-1, n=868,q=144,u=6,r=4 with nonzero resultant 5^4+2^144 divisible by 31249. Small ordinary closures are not full H2 solutions. Synthetic labels may be repeated/composite; integer profile checks are implications, not actual prime configurations. BigInt and exact Bareiss determinant; no floating comparisons. Finite checks are not the universal proof.

Reproduce from report directory:
node audit.mjs > /tmp/root-local-audit.json
cmp verification.json /tmp/root-local-audit.json

Local command-v lean/lake/elan not found, no new Lean kernel/axiom verification. No official submission, assignment or old-repository changes. M/C only. Original H2/#1052 OPEN. New results narrow the escaping regimes but do not prove a universal a,e,X,k or residual cap. Need rule out high local charge count in both source trees or obtain additional uniform relation from actual prime-order constraints; do not assume the sought cap.
