# Arbitrary branched pure returns: projection bounds, exponent clusters, and the exceptional unit skeleton (2026-12-08 JST)

Status M/C/O: paper proof and exact arithmetic regressions; literal H2 remains OPEN. Exact assigned target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985 reread unchanged, both e parities and all original filters. Start main 2dac1ca356d4cfe06f69b6ac6c5389ed2057ee59, ledger dfbb3ab78e47ef282cd6adba8f3556f5764835a0 (1397241 characters). Retrieved full ledger, reviewed recent entries and targeted historical results. Read relevant proof files: multiray-tail-budget 1b7e384e409731efca15f58350b6babe6b39e621, star-extensions 968b284cf2395580be8867f5cb9a5f6d75604cbb, transition-digit-runs 44a3389eaaf0352e2958d763347734d6e3cc3dbb, charged-denominator-fibers 07bf7a998158d6d852588eb5975da5d739ced0a5, modular-segment-cover ccfcaad1f180d57f2bbc76c08cf2496166bedba9, exact target, prior literature audit 140db5f45620d39012c9a2317920b06208f47f2c, workflow, verification, source pointer. Compared previous antichain and polynomial-root arguments in ledger. Not archive-wide independent reproof or worldwide priority claim. New proof uses elementary polynomial arithmetic, Cramer's rule, and the intermediate value theorem; no external quantitative theorem required. Public Erdős #1052 and Formal Conjectures were retrieved, both mark the problem open. Classical literature audit reused, not a new comprehensive reread of all papers.

## 1. Setup and scope

Exact positive E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
with a,e>=1, finite distinct ordinary primes p outside {2,5}. Ordinary valuation one gives disjoint complete binary and five forests. Compare TWO actual E at the same e, old binary exponent b and new a>b, with proper binary forest inclusion. All newly added rows are pure: their five-charge is zero. The entire induced new forest U may have arbitrary depth, branching and width; old roots may be attached at any level, no bottom-only hypothesis. Every old internal vertex retains its unique supplier and cannot be used again. Let A_v be the product of the old true roots consumed by a new row v, empty product1. These products are pairwise coprime. Let C be 5^c times all untouched old true roots; direct c=v5(2^a+1)=v5(2^b+1) is unchanged since e and all old charges are fixed and new row charges vanish. Thus C exactly equals gcd(2^b+1,2^a+1); it is 1 or 2^g+1, g=gcd(a,b), the latter iff both a/g,b/g odd. All these identities follow from unique supply.

A leaf below means a leaf of the induced NEW forest, not necessarily of the full prime tree: it may consume old roots. Let L>=1 be the number of these leaves, with s_i>=1 their own binary heights, A_i their old-root products and X_i=2^s_i A_i. Let K=sum internal own heights, n_int=number of internal new vertices<=K, B=prod_(internal v) A_v, J=L+2K+ceil(log2 B)+2. Define F(U)=prod_(p in U)(1+1/p). Fixed e fixes X,Y, so

F(U)=(1+2^-b)/(1+2^-a)<1+2^-b,
C B prod_i A_i=2^b+1,
a=b+K+sum_i s_i.

Every new prime p>2^b, in particular X_i>2^b+1. Hence 2^s_i>C B prod_(j!=i)A_j. We have b>=2, since b1 forces binary root3, and the components 2 and3 already give abundance2, incompatible with the additional 5^e component.

Theorems (all actual E, not just H2):
(A) For arbitrary U,
a<=2^L b+(2^L-1)K+2^(L-1) floor(log2(5L)).
(B) For L>=2, if the constant projection described below satisfies C P(0)!=1, then
**b<=2J+L! 2^L (6J+3)**,
and (A) bounds a. Thus fixed L and bounded K+log2 B suffice in this branch. No assumption on individual first heights, old root sizes, e or X.
(C) If L>=2 and C P(0)=1, then C=B=1, b,a multiples of4, their dyadic valuations differ, e even, all internal heights are 1, every internal vertex has an even number of immediate new leaf children, no singleton new component, L even and K odd. Writing m=min s_i, the second smallest s_2<=m+K and b<2m+K. If v2(b)+1>=L, then
**b<=3K+2L-3**.
All bounds concern arbitrary exact transitions of the stated type. They do not assert that arbitrary H2 candidates admit such a transition.

## 2. Multiaffine polynomial and arbitrary projection bounds

For each leaf i let f_i=X_i-1. For an internal vertex v set
f_v=2^h_v A_v prod_(new children u) f_u-1.
Let P=prod_(new true roots v)f_v. Descendant variable sets are disjoint; hence P is integer multiaffine in L variables. Its value at the actual X_i is the new true root product. Every f_v(0) is an odd nonzero integer, as are all partial evaluations when leaf variables are specialized to even integers.

The coefficient l1-norm is bounded by
||P||_1 <= 2^L prod_(internal v)(2^h_v A_v+1)
<= 2^(L+K+n_int) B <=2^(L+2K)B <=2^(J-2).
The first inequality uses ||f_i||=2 and all child norms >=1 (their constant coefficients are nonzero). The complete endpoint identity is
C P(X)=2^a+1.

Reindex leaves so s_1<=...<=s_L; set m=s_1, S_k=sum_(i<=k)s_i.
Select one new child per internal vertex. The selected edges partition U into L upward paths beginning at its induced leaves. Along an edge q>=2p-1. Comparing to the exact doubling chain 1+2^j(p-1), whose finite abundance telescopes to (2^j(p+1))/(1+2^j(p-1)), gives path abundance <=(p+1)/(p-1). For m>=2 every initial leaf p>=2^m-1, so F(U)<=(1-2^(1-m))^(-L). The exact ratio gives
(2/5)2^-b <= 1-1/F(U) <= L 2^(1-m),
since a>=b+1 and b>=2. Hence m<=b+floor(log2(5L)); m1 satisfies this trivially.

For k>=1 define partial P_k by using actual X_i for i<=k and zero for all other variables. Every evaluated bottom is either -1 or an actual prime >2^b. Every ancestor of a selected bottom has absolute value >1: all sibling values are odd nonzero, and |2^h A product-1|>=2|selected child|-1. Hence |P_k|>1, so C P_k-1!=0 regardless of signs or branching. This is the crucial nonvanishing for general partial projections (including upper attachments). Modulo 2^s_(k+1), all omitted X_i are zero, and 2^a is zero, so 2^s_(k+1) divides C P_k-1. Also
|C P_k-1| <= (2^b+1)2^(K+n_int+S_k)+1 <2^(b+2K+S_k+1).
Indeed selected bottom absolute values <2^s_i A_i, unselected values1<=A_i, and each internal absolute value <=(2^h A_v+1) times the product of absolute child values. Consequently
s_(k+1)<=b+2K+S_k, S_(k+1)<=2S_k+b+2K.
Induct:
S_L<=2^(L-1)m+(2^(L-1)-1)(b+2K).
Adding b+K, using the bound on m, proves (A).
In particular for fixed b,L, a is bounded by a linear function of K irrespective of old attachments. This replaces the exponential dependence on the number of all new rows in older bounded-edit estimates by an exponential only in the number of induced leaves; arbitrarily long internal chains are accounted for through K.

## 3. Nondegenerate cofactor and minimum leaf

Suppose L>=2 and C P0!=1, P0=P(0). From full endpoint congruence,
C P0==1 mod 2^m,
so 2^m<=|C P0-1|.
If C=2^g+1>1, first growth gives m>g. P0=1 would make C P0-1=2^g, impossible. Reducing mod2^g yields P0==1 mod2^g, so 2^g<=|P0-1|<2^(J-1), and C<=2^J. The same bound holds for C=1. Using ||P||<=2^(J-2) gives m<=2J. This argument does not assume any sign for P0. Let U0=2^m and V=C B prod_(i>=2)A_i=(2^b+1)/A_1. By first growth V<U0<=2^(2J), and therefore all A_i for i>=2 are less than 2^(2J), while s_i>b-2J for i>=2. No upper bound on A_1 has been assumed.

## 4. Exponent clusters exclude all nondegenerate large-b cancellations

Eliminate the possibly enormous A_1. For independent variables z,y_2,...,y_L define
Q(z,y)=V C P((U0/V)(z+1), A_2 y_2,...,A_L y_L) - V - V 2^(m+K) z prod_(i>=2)y_i.
P is multiaffine; V clears the only denominator, so Q is integer multiaffine in L variables. Q(2^b,2^s_2,...,2^s_L)=0 by the exact old/new equations. Norm bound:
||V C P(substitution)||_1 <= C ||P||_1 max(V,2U0) prod_(i>=2) A_i
<=2^J 2^(J-2) 2^(2J+1) 2^(2J)=2^(6J-1).
The two subtracted monomials have total norm <=2^(2J)+2^(4J+K), K<=J. Thus ||Q||_1<2^W where W=6J+3. At most 2^L monomials.

Elementary exponent-cluster lemma. Let a multiaffine integer polynomial Q have norm <2^W, and Q(2^u_1,...,2^u_L)=0 at a nonnegative integer exponent vector u. Sort all nonzero terms c_alpha 2^(alpha dot u) by their exponents, cutting between successive exponents whose gap is at least W. Each resulting block sums to zero exactly: the lowest block has absolute sum <2^(E+W), E its largest exponent, while the remaining sum is divisible by 2^(E+W); iterate. Within any block exponent differences have absolute value <2^L W. For one representative alpha0 per block impose (alpha-alpha0) dot x=(alpha-alpha0) dot u for all its monomials. This integer linear system has entries in {-1,0,1}, RHS bounded by D=2^L W, rank<=L and is consistent. Pick independent rows/columns, set other coordinates to zero, and solve the resulting nonsingular system. By Cramer's rule the obtained rational solution y obeys |y_i|<=L! D (numerators bounded by L!D, nonzero integral denominators >=1). Rank0 uses y=0. All original equations hold by consistency and row dependence. If every u_i>L!D, then u-y is a strictly positive rational vector in the homogeneous kernel; clear denominators to obtain positive integer d_i. Slopes alpha dot d are constant within each block. Therefore
Q(2^u_1 t^d_1,...,2^u_L t^d_L)==0
identically as a polynomial in t, because each block already sums to zero at t=1. Empty polynomial causes no difficulty: take any positive direction.

Apply to u=(b,s_2,...,s_L). If b>2J+L! 2^L W, every u_i>L!D, so the identity holds with ALL d_i positive. This is impossible for the actual forest polynomial: select a bottom j>=2. Under this substitution its polynomial is A_j 2^s_j t^d_j-1, negative at0 and equal to the actual positive prime at1, hence has a zero at some t in (0,1). If it is not a true root, its parent polynomial is -1 at this zero and positive at1, hence also has a zero strictly between it and1. Induct along ancestors until one true root polynomial vanishes at a positive t<1. Other leaves (including leaf1 with substituted (U0/V)(z+1)) cause no problem: every expression is a real polynomial and has its actual positive value at t=1. The full product P then vanishes, but
Q= -V [1+2^(m+K) z prod_(i>=2)y_i] <0
at this positive t, contradiction. No assumption of noncancellation, irreducibility, fixed source-prime count, or external S-unit theorem. The second leaf j>=2 is essential. Therefore b<=2J+L!2^L(6J+3), proving (B). This handles exact vanishing of ANY collection of coefficient blocks, including the previous zero-constant residual, without needing an actual intermediate solution. For fixed L, divergence of b in the nondegenerate branch requires K+log2 B to grow at least linearly in b.

## 5. Exact exceptional unit skeleton

Assume C P0=1. C positive odd, hence C=P0=1. Every root constant is +/-1. At any internal vertex a constant equal to -1 is impossible (nonzero child product); a constant +1 requires 2^h A_v prod child constants=2. Thus h=1,A_v=1 and all child constants +/-1 with product+1. Descend inductively: every internal constant +1, every internal h1,A_v1; B=1, and each internal vertex has an even number of immediate new leaf children.

Every pure NEW true binary root has h1. If a even, its order of2 is divisible4, so p=1 mod4. If a odd, quadratic reciprocity yields p=1 or3 mod8 (since (2/p)=(-1/p)), thus h<=2; source already supplies3, every other ordinary prime is1 mod3, and children of a new root cannot include3. Its pure successor requires odd h, hence1. As new labels>2^b>=4, no small prime exceptions. A singleton new root then p=2 A_i-1>2^b forces C prod_other A_v<2 and equals1 by oddness, consuming every old factor. A second singleton would have p=1. Thus at most one singleton; P0=1 requires an even number of singleton roots, hence none. All leaves have parents, L even.

If b odd, old source supplies3; C=1 and B=1 force it into some A_i. Then new bottom p_i=2^s_i A_i-1 is2 mod3 and supplies3; all its other ordinary new siblings are1 mod3 by unique supply. Its internal parent has h1 and A_v1, so is divisible by3 and >3, impossible. Thus b even. C=1 implies c=0; even b with c0 means b multiple4. Old source 2^b+1 is2 mod3 with no factor5 or3, so exactly one old true root is2 mod3 and supplies3 internally. All new ordinary rows are therefore1 mod3; e cannot be odd (its source would supply3). New a cannot be odd, since its true root3 would have an old internal supplier (also all new roots>2^b). Thus a multiple4 as well. Since C=gcd plus-powers=1, v2(a)!=v2(b). Exactly one A_i is2 mod3 and the remaining A_i are1 mod3; the bottom pure row congruence forces exactly one s_i even and all others odd. L even makes sum s_i odd, and a-b even forces K odd. These are necessary conditions, not existence claims.

Let d_i be the number of internal ancestors of leaf i, 1<=d_i<=K. At all-zero input the coefficient of X_i in P is -2^d_i: its immediate parent has product of other child constants -1, subsequent ancestors multiply by +2, other true-root constants +1. With just the smallest-height leaf activated, P_1=1-2^d_1 X_1. Since 2^s_2 divides P_1-1, s_2<=m+d_1<=m+K. First growth for both bottom labels implies 2^(s_1+s_2)A_1 A_2>(2^b+1)^2, A_1 A_2<=2^b+1. Thus b<s_1+s_2<=2m+K.

Write k=v2(b)>=2, then every old ordinary source root is1 mod 2^(k+1) by its multiplicative order, so each A_i is1 mod 2^(k+1). All polynomial monomials of degree>=2 evaluated at actual X_i are multiples of 2^(2m). Because a=b+K+sum s>=2m, the endpoint identity yields
sum_i 2^(s_i+d_i) A_i ==0 mod 2^(2m).
Let m0=min_i(s_i+d_i)<=m+K. If 2m<=m0, then m<=K. Otherwise divide by 2^m0 and reduce mod2^t with t=min(2m-m0,k+1), obtaining
sum_i 2^(s_i+d_i-m0) ==0 mod 2^t.
The sum of L powers of2 with minimum exponent0 has valuation at most L-1: each increase of the least surviving exponent requires pairing two copies at the least exponent, reduces term count at least one, and increases that exponent by one. Thus t<=L-1. When k+1>=L, we get 2m-m0<=L-1, hence m<=K+L-1. Combined with b<2m+K gives the integer bound b<=3K+2L-3, proving (C).

Literal H2 endpoints with b satisfying all original filters and c0,b even have v2(b)>=20 (k2..19 excluded). Therefore for H2-to-H2 pure transitions with 2<=L<=21, BOTH the nondegenerate and degenerate branches are effectively bounded at fixed L,K,B. Any degenerate transition not covered by the stronger bound requires v2(b)+1<L; on literal H2, L>=22. This statement does NOT prove bounded L or K or log B. For odd e the entire degenerate branch is impossible by the elementary argument above.

## 6. Chain corollary and remaining scope

For a nested sequence of actual E at the same e with pure transitions and uniformly bounded L,K,log B, if every transition has at least two induced leaves, it cannot be infinite. Nondegenerate steps have uniform b bound by (B), high-dyadic degenerate steps have uniform b bound by (C). Remaining degenerate steps depart from dyadic layers 2<=v2(b)<L-1. In a nested sequence each such layer can be left at most once: a fixed ordinary root of 2^(2^k)+1 divides every source in that layer (k>=2 gives no5); after a different dyadic layer is reached, plus-power gcd1 forbids it as a true root, so it becomes an old internal vertex and can never again be a true root under unique supply. This is the earlier no-resurrection mechanism rederived, combined here with the new bound. Finite number of possible departing low layers, so no infinite sequence under the stated complexity assumptions. Single-leaf steps are not included in this corollary; previous single-path chain results are distinct.

This strengthens previous bottom-attached multiple-ray bound to arbitrary branching and distributed attachments, but with weaker constants and with the explicit low-dyadic exceptional skeleton. Does not assume that constant projection nondegeneracy holds universally. There is still no proof that any general H2 candidate admits a nonempty exact return, or that L,K,log B are uniformly bounded, or that the residual low-dyadic high-leaf skeleton is impossible. General unbounded-X and incomparable/return-free candidates remain. No uniform a/e/X cap or full H2 proof, no completion percentage increase.

## 7. Executed verification

V8 BigInt audit.mjs executed twice, identical output: 1720 synthetic source profiles, 11289 polynomial nodes, 6189 partial projection checks, 1721 norm bounds, 132 triggered cofactor/substitution checks, 126 degenerate skeletons, 622 linear coefficient checks, 60 triggered degenerate second-leaf congruences, 10000 carry profiles, 716 exact rational linear systems and positive kernel directions, 1881 exponent clusters, 1600 path envelopes. Three genuine E controls (a,e)=(2,1),(6,1),(18,4), all outside H2, 7 nonempty pure cuts, 1 exact return (6,1)->(2,1), with one induced leaf, ZERO multi-leaf exact returns or H2 witnesses. Constructed source, degenerate and cluster profiles are not asserted prime forests or actual solutions. Finite checks are regressions, not proof. Audit commit cf90ac144afa7463a71154b4202f70074b37eb61 blob 1412b172a0f469d87ba6fcc2ed90410a5dc89b41; output commit 3f5b927babd4e72f95e691f5b6ab882265e99d60 blob b7c0708d3872f91165e55d10f082392e10898734; exact immutable readbacks. Local command -v lean/lake returned no executables; no new Lean/kernel/official checker. No official submission, old-repo, assignment/lease or automation changes.
