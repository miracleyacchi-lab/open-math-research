# Erdős 1052 — ideal oscillation, cumulative path residue compression, and a universal zero-resultant fallback

2026-12-04 JST. M: mathematical derivation. C: executed exact arithmetic regressions. O: original H2 remains OPEN. This is a necessary inequality for all scales, not a proof that the required phase widths are uniformly small.

## 1. Setting and provenance

Use the exact FiveSupport balance E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where P is a finite set of distinct ordinary primes excluding 2 and 5, and a,e>=1. Exact ordinary-prime multiplicities give unique supply and disjoint complete decreasing rooted trees D2,D5. Set c=v5(2^a+1)<=2 (inherited), X=c+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h, h=v2(p+1), w=v5(p+1), alpha=log2 5. Then 2^Y<5^X<2^(Y+1), X>=1, and F(P)=prod_(p in P)(1+1/p)<2. Any disjoint subcollection also has F<2.

Starting ledger 2275650c8ede7c2bbbc96267f023481875cadf15 (2022 lines), LEDGER_SOURCE and VERIFICATION checked. Exact original H2 saved type b4cacd7f1dd8fc29de375938c713eb77fdb3a623 unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Goal uniform absolute bound on a. The preceding interrupted conversation was already saved as primitive-laurent-factor, proof f1da7f7db5d8ec70f20d856ed6cca2c715c2746e. The later all-denominator report 4f0706691136d127803369f30c41ebb5d5aca3ab was also retrieved. Reviewed fractional-laurent-norm, order-weighted-resultants, coupled-transfer-determinants, earlier circular-packet and path-compression records. The previous irreducible binomial-factor envelope is inherited, not a new result. No exhaustive line-by-line reproof or literature-priority assertion. Public problem search index at https://www.erdosproblems.com/1052 lists the question OPEN; direct page fetch blocked. No new external analytic theorem.

## 2. Exact ideal oscillation replaces total absolute errors

Take ONE genuine complete ordinary-prime tree with root p dividing beta^n+1, beta=2 or 5, gamma=7-beta, n>=1. Write
p_v+1=beta^(b_v) gamma^(t_v) prod_child p_c,
H=sum b, T=sum t, F(tree)<2. Exact cancellation gives pF=beta^H gamma^T. The own exponents b are nonnegative, and all ordinary labels are odd. In beta2 every b>=1; in beta5 every t>=1. Take arbitrary q>=1 and integers j_v>=0, J=sum j.

For an ancestor-closed ideal A (including empty) put H_A=sum_A b, J_A=sum_A j, E(A)=q H_A-n J_A. Define m=min E(A), M=max E(A), Delta=M-m, I=number of ideals. Since empty ideal weight 0, m<=0<=M. No restriction on the number of marked vertices or on the degree of the resulting polynomial.

Construct fractional Laurent polynomial f_v=beta^b gamma^t Z^(-j) prod f_child-1, P=Z^J f_root. Integer polynomial P has P(1)=p and degree<=J. Fully expand without collapsing any subtree: there is one signed term per ideal, of the form +/- beta^(H_A) gamma^(T_A) Z^(J-J_A), where T_A=sum_A t. This expansion includes the constant Laurent term from the empty ideal. Coalescing monomials can only improve the following bound.

Choose a monic factor U of Z^q+beta^n with p dividing U(1). In beta2 take U irreducible; in beta5 use the full binomial. D=deg U, theta=D/q<=1, R=Res(U,P). Both polynomials vanish at 1 mod p, so p divides the integer R. All roots z of U have complex absolute value beta^(n/q) and beta-adic valuation n/q. Every ideal term of P(z) has beta-adic valuation >=(nJ+m)/q; its complex absolute value is <=beta^((nJ+M)/q) gamma^T. Thus
v_beta(R) >= D(nJ+m)/q,
|R| <= beta^(D(nJ+M)/q) gamma^(DT) I^D.
Here nJ+m>=0 because each J_A<=J and H_A>=0. If R is nonzero, remove its forced beta-power (p!=beta) to obtain the new exact-width inequality
**log_beta p <= theta [Delta+q(T log_beta gamma+log_beta I)].**       (O1)

Unlike the previous upper bound sum|q b-n j|, this uses the actual oscillation of ideal weights. It can be computed without enumerating ideals. For each subtree with vertex weight z_v=q b_v-n j_v:
m_v=min(0,z_v+sum_child m_c),
M_v=max(0,z_v+sum_child M_c),
I_v=1+prod_child I_c.
The root values give m,M,I. Delta<=sum_v|z_v| always, but can be much smaller.

## 3. Universal binary zero fallback: no extra nonvanishing hypothesis

In beta5, P mod2=Z^J and the full binomial has odd constant. Therefore the full resultant is nonzero for every q,j, so (O1) with theta=1 holds unconditionally.

In beta2, use the proved paper envelope of Section 2 of ../primitive-laurent-factor-20261204/PROOF.md: every monic irreducible U dividing Z^q+2^n has
0<U(1)<9*2^N, N=nD/q integral.
This is the only previous binomial-factor theorem needed here. The earlier all-denominator H2-specific case classification is not needed for the following universal inequality.

If R=0, then irreducible monic U divides P over the integers. Since p divides U(1) and P(1)=p, U(1)=p. Consequently exact tree cancellation gives
2^H 5^T=pF<18*2^N<32*2^N,
so H<=N+4.

If J=0 then P=p constant and R cannot vanish. If J>0, choose a deepest positive j vertex. Its descendants are constant, its Laurent value at1 is its positive prime label, and its value tends to -1 as the positive real variable tends to infinity. It has a positive real root greater than 1. This propagates to every ancestor: at a positive root of a child the parent's value is -1 while its value at1 is positive. Hence P has a positive real root. U divides Z^q+2^n, so U has no positive real root. If J<=D, divisibility U|P and deg P<=J force P to be a constant multiple of U, a contradiction. Therefore J>=D+1.

The full ideal weight is qH-nJ and is >=m>=-Delta. It follows that
n(D+1)<=nJ<=qH+Delta<=nD+4q+Delta,
hence **R=0 implies n<=Delta+4q**.                               (Z)
This is for the SELECTED irreducible factor U, not every zero full resultant.

Since p<=2^n+1, log2 p<n+1<=Delta+4q+1. The nonempty tree has I>=2 and q>=1, so 1<=q log2 I. Combining with (O1) when R!=0 proves for all q>=1, all nonnegative j, and every such genuine binary tree
**log2 p <= Delta+q(T log2 5+log2 I+4).**                        (O2)

This is an unconditional inequality on actual quantities at arbitrary n and q, including genuine zero-resultant cases. It does not assert that every determinant is nonzero. It has no need to exclude roots 3,13,41 or require a prime exponent, small gcd, or small q. The +4 per root is a deliberate uniform fallback cost. If U(1)>p or the selected resultant is independently nonzero, use (O1) instead; the earlier H2 all-denominator theorem can also reduce the fallback cost on its applicable roots, but is not required here.

## 4. Two rounding constructions for arbitrary branching

### 4.1 Exact maximum-antichain rounding

For every subtree let H_v be its total own charge, s_v=floor(q H_v/n), r_v=q H_v-n s_v in [0,n). Choose j_v=s_v-sum_child s_c>=0, since floors of the sum plus the nonnegative own exponent dominate the sum of child floors. The total j in a subtree is s_v.

The complement of any ancestor-closed ideal is the disjoint union of complete subtrees at an antichain A (allow A empty, and root for the empty ideal). Then
E(ideal)=r_root-sum_(v in A) r_v.
Its maximum is r_root, since all r>=0. Thus the exact oscillation is
**Delta=max_antichain sum_(v in A) r_v.**                        (A)
It is computed by D_v=max(r_v,sum_child D_c), including D_leaf=r_leaf. This is an actual arithmetic bound valid without a depth or width cutoff. For a unary tree it is just the largest of the subtree residues. It need not be optimal over all rounding choices.

### 4.2 Circular path rounding

Partition the ordinary tree into vertex-disjoint downward paths by choosing one child at each nonleaf. For each path of length l (number of vertices), list own-charge prefix sums S_0=0,S_1,...,S_l. For any positive modulus m0 and multiplier k0>=1, form the residues k0 S_j mod m0 on the circle of circumference m0. Let G be their largest cyclic gap (G=m0 for a single residue), C_path=m0-G the shortest containing arc's length.

Lift all residues into the arc interval, then translate by the lift of residue 0 so that the first lift r_0=0. All r_j lie in an interval of length C_path<m0 containing 0. Let L_j=(k0 S_j-r_j)/m0. Consecutive differences satisfy
m0(L_j-L_(j-1))=k0 b_j-(r_j-r_(j-1)) > -m0.
The left side is an integer multiple of m0, so L_j-L_(j-1)>=0. Thus assigning these increments as j_v is admissible even when some own charge is zero.

Choose m0=n,k0=q. Each ideal meets any path in a prefix (or empty), so its contribution is one of the lifted residues. Therefore
**Delta<=sum_paths C_path(q,n), I<=prod_paths(l+1).**             (P)
This is a genuinely cumulative approximation, not a separate approximation of each own charge.

For comparison, in an abstract unary height profile with even length l, take successive pairs u+1,u-1 or u-1,u+1 with arbitrary choices of signs, u>=4, and n a positive multiple of u, q=n/u. Prefix residues lie in {0,1,u-1} modulo u. Cumulative oscillation <=2q, while rounding each height to its nearest multiple gives sum of absolute errors l*q. The ratio can grow without bound, and signs need not repeat periodically. This illustrates improvement of the estimate; it does not assert such a height word gives prime labels or an actual solution.

## 5. All-scale aggregate theorem

Take any nonempty collection of disjoint complete trees at the SAME source beta^n+1, F(collection)<2. Choose arbitrary path partitions of every tree. Define H=sum own charge, T=sum cross charge, r=#roots, I_i=#ideals of each full tree, and
B=T log_beta gamma+sum_i log_beta I_i+4r*1_(beta=2).
One can use the larger explicit path entropy sum_paths log_beta(l+1) instead of sum log I_i. Let L=log_beta(prod roots), c_beta=log_beta 2. Exact cancellation gives H=L-T log_beta gamma+log_beta F<L+c_beta.

For an arbitrary integer 1<=u<=n choose circular lifts of the prefix sums along each path with m0=u,k0=1. Write C=C(u)=sum shortest arc lengths. Choose q nearest n/u, eta=|qu-n|<=u/2. The endpoint assigned exponent on each path is at most (H_path+C_path)/u. At prefix S_j its weight q S_j-n L_j=q r_j+(qu-n)L_j. Because L_j is nondecreasing, its oscillation is at most q C_path+eta*(H_path+C_path)/u. Summing over paths, using (O1) for beta5 and (O2) for beta2, proves
L<=q(B+C)+(eta/u)(H+C)
and hence, setting delta=eta/u,
**(1-delta)L <= q(B+C)+delta(C+c_beta).**                        (S)
This proof includes any ties in nearest-integer rounding and any ties among largest cyclic gaps.

Suppose actual root mass L>=n/(2t), t>=1. Since delta<=1/2 and q<=3n/(2u), (S) yields
L<=2q(B+C)+C+c_beta.
Multiply by u/n<=1 and compare the assumed mass:
**u<=2t(3B+4C(u)+c_beta), for EVERY integer 1<=u<=n.**           (G)
For u dividing n, eta=0, giving stronger
**u<=2t(B+C(u)).**                                               (G0)
No bound on the number of levels, branches, vertices, path lengths or exponent primes was assumed. The inequality concerns actual phase widths of all paths and is valid on arbitrary complete source packets, not just a single prime-index branch.

For example, for fixed t and positive constants K>=1, 0<=theta<sigma<=1, a collection with some actual scale u>=n^sigma and B+C(u)<=K n^theta must obey
n^(sigma-theta)<=2t(4K+c_beta), hence
n<=[2t(4K+1)]^(1/(sigma-theta)).
This is an explicit conditional finiteness cap with C a cumulative phase width, not an assumption that a good scale always exists.

## 6. Actual simultaneous source consequences

Apply (G) to the full binary source with n=a>=10, beta2 and t=1. Its root product is (2^a+1)/5^c>2^(a-5)>=2^(a/2), using c<=2. Let B2=(X-c)alpha+sum_D2roots log2 I_i+4r2, and C2(u) from any path partition. For every u<=a,
**u<=6B2+8C2(u)+2**; if u|a, **u<=2(B2+C2(u))**.
No prime-index assumption. Empty or small binary source is irrelevant for an unbounded-a sequence.

A simple unconditional estimate for B2 uses the actual leaf count L2. Pure leaves have distinct h (since p=2^h-1), so L_pure(L_pure+1)/2<=a, and mixed leaves count<=X. Thus L2<=sqrt(2a)+X. Every selected path ends in a distinct leaf, N2<=a, r2<=L2, and each path entropy <=log2(a+1). Hence
B2<=alpha X+(sqrt(2a)+X)(log2(a+1)+4).
In particular on any hypothetical escaping sequence with X bounded, for every fixed 1/2<sigma<=1 and u=floor(a^sigma), **C2(u)>=u/8-o(u)**, for EVERY path partition. This is a necessary dispersion of cumulative phases, not just large individual residual sum or many distinct levels. More generally if a>=10 and for some actual u>=a^sigma, B2+C2(u)<=K a^theta with theta<sigma, then a<=max(10,(8K+2)^(1/(sigma-theta))). Such a favorable scale is not proved to exist on every balance.

For full D5, n=e, beta5, c5=log_5 2<1/2, t=1, root mass>e-c5>=e/2. B5=c5 Y+sum log_5 I_i<=2c5Y<2X because each ordinary vertex uses >=1 dyadic unit and I_i<=2^(#vertices). Hence for every integer u<=e,
**u<12X+8C5(u)+1**, and for u|e, **u<4X+2C5(u)**.
These inequalities and the binary ones hold simultaneously at independently chosen scales u2,u5 with the SAME actual X. In particular e greatly larger than X forces large cumulative phase width on the five source at every scale much larger than X. They give new necessary conditions also for nonperiodic unary words, but no proof of a bound on X or elimination of diffuse profiles. The two-prime exponent branch is not solved.

## 7. Executed verification and limitations

Primary [audit.mjs](audit.mjs) commit 6f18e8b0a8623cd10d3061fc6aa945c5c537f5f3 blob fb96c555b7fa8d43cbbf917783d06ec2be80e88d, [verification.json](verification.json) commit 0a70f86d78db67b39731ee05694854dac4a365d4 blob 26024ac83d9ec5e482fafadc970f35e5f06af1b9. Two final runs identical. 450 synthetic trees, 8036 enumerated ideal sets/recurrences, 2326 range checks, 675 subtree-rounding and integer-scale checks, 3082 circular path lifts, 3118 polynomial checks, 897 exact full resultants and valuation/norm bounds, 45 actual local prime trees, 429 nonzero actual full-resultant checks, 18 full-zero controls, 1 documented selected-zero polynomial n6,p13,q4, 300 numerical nonperiodic height profiles, 8266 aggregate implications and 18 aligned cases. The initial equality assertion about the individual errors of the lifted heights failed at ties in circular cuts (e.g. modulus 3). Corrected it to the true necessary lower bound; the ideal-width theorem and symbolic proof did not require that equality.

Independent [independent.py](independent.py) commit 379b5f359a8430871f74c38ce8fb2ea53243c1a9 blob 135fa32ae053cb9a04b829dea9d9a0a0531592bb, SHA256 3b1410a0191a4e021bd3401ba3ca5cc8bc2c29c7e6ca776fa520342a648790ac; [independent.json](independent.json) commit 5304d5cde3ed2e9aaa3414f4b27fffaab3e16e03 blob 35b23015791029ec5d0f0e5597db467b354121bc SHA256 d6647244227353c72b681a8d10eab7fe8812ea35d77e7ed13b86a850a1796866. Python/SymPy 1.14.0 executed twice, cmp exact. Both remote Git blobs checked against local git hash-object. 27 genuine local binary trees, 648 selected irreducible-factor tests (216 each arbitrary assignments, subtree rounding, path rounding), 621 nonzero selected resultants with exact valuation and norm checks, 27 zero selected resultants satisfying (Z), all 648 uniform bounds passed. This independent test distinguishes selected zero from full zero. Local trees are not necessarily whole E, let alone H2. Some primary synthetic labels composite or repeated. Finite tests do not establish the universal claims.

Reproduce node audit.mjs and python independent.py, cmp each with its JSON file. Local command -v lean/lake absent. No new Lean kernel or axiom audit for this theorem. Previous all-denominator import commit f59fcbfa94ad67f6b157203ec910c710e9bce0aa run 47306902147 now confirmed completed success by GitHub API, independent of today's proof. No new official submission, assignment, lease, beat/note, or old-repository writes.

O. No absolute upper bound on a,e,X. The new all-scale oscillation constraint improves the actual-cost framework and avoids arbitrary-denominator zero exceptions by a fallback. Proving small cumulative phase width at a suitable scale, or deriving a contradiction from simultaneously dispersed profiles, is still required. Original H2/#1052 OPEN.
