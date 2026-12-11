# Erdős 1052 — marked-width phase approximation and parity-protected odd-quotient support gaps

2026-12-12 JST. Paper-level partial results; neither original H2 nor either R2 child is closed. No Lean/kernel/official-checker verification. The current shared ledger was read at blob `056ab20a3ab3b9a01f271825fec79196d0f099eb`; its last entry was joint-moving-alphabet-packets-20261212. The live official R2 re-read returned HTTP 429, so no retries or repository writes are attempted this turn. The exact R2 blob `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6` was read in earlier turns. Both exponent parities and the sibling with 8 dividing e remain in scope because the lemmas below use only the broader exact balance.

Credit: `optimal-phase-basis-20261204` (ancestor-ideal phase width, cumulative approximation), `local-primitive-index-cap-20261205` (five-source Laurent resultant), `adaptive-root-multiscale-budget-20261205` (thresholded own-charge marking), the earlier full-source active-path norm/ideal-support gap, `cyclotomic-active-rank-20261208` (marked source equations), `antichain-quotient-projection-20261208` and `quotient-signed-residue-cuts-20261209` (local odd quotients), `constant-loss-charge-rank-20261211` (ranked source charges). The first theorem is a more explicit marked-width corollary/refinement of prior phase machinery. The second extends the support-gap argument to a local odd quotient using a monomial parity marker; it does not require the top source or other packet transfers to be controlled. No exhaustive novelty claim or archive-wide independent reproof.

## 1. Exact balance and notation

(E): `(2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p`, with distinct ordinary primes P outside {2,5} and a,e>=1. Ordinary prime valuation one gives unique supply and a finite forest of ordinary descendants of the two sources; children are strictly smaller. Each row is `p_v+1=2^h_v 5^w_v prod_child p_u`, h_v>=1, w_v>=0. Descendants of disjoint source factors have disjoint labels. All ordinary abundance products F(S)=prod(1+1/p) are <2.

For any forest and threshold T>=1, mark M_T={v:w_v>=T}. Let R_T=|M_T|, B_T be its maximum antichain size (in the actual ancestor order), and W_<T=sum_{v not marked}w_v. A deepest mark is a marked vertex with no marked strict descendant. The number of deepest marks equals B_T: they form an antichain, and any other marked antichain injects into their descendants since its rooted subtrees are disjoint.

Choose one child at each nonleaf to continue its downward path, preferring a child having a marked vertex in its subtree whenever such a child exists. This partitions the vertices into disjoint downward paths. Exactly B_T paths contain marks: any such path continues to a deepest mark, and every deepest mark lies on a unique such path. Call these active paths. Any ancestor-closed ideal intersects every path in a prefix, and its marked intersection is a marked-poset ideal. If active paths contain r_i marks, I_T (number of marked-poset ideals, including empty) obeys

`I_T <= prod_i(1+r_i) <= (1+R_T/B_T)^B_T`, for B_T>0.

For B_T=0, R_T=0 and I_T=1. No upper bound on all leaves, number of vertices, or unmarked depth is used. Each marked leaf is a deepest mark; hence at most B_T marks are actual leaves. Every other marked vertex contributes to the exact R2 internal-exception count, since w_v>=1 implies smooth multiplier !=2.

## 2. Cumulative marked phases at a primitive five-source packet

Write e=b*u with b dyadic, u odd. For d|u let A=Phi_{2d}(5^b), m=bd, D=b*phi(d), t=ceil(m/D), and take its full ordinary descendant forest. The root product equals A/2^v2(A), v2(A)<=1. Mobius normalization gives A/5^D>=3/4, since the sum of all 5^-j for j>=1 is 1/4 and each signed factor is >=1-5^-j. Thus ordinary root log_5 mass L_root>D-1; in particular L_root>D/2 for D>=2. All roots divide 5^m+1. Define c=v2(A)+sum h_v>=1, N<=c.

For each tree i, on each selected path P define S_{P,j} as the sum of **marked** w-values in its first j vertices (S_{P,0}=0). Let k_i be the number of distinct nonzero residues modulo m among these S_{P,j} within tree i. Let k=max_i k_i, B=B_T, U=W_<T. In particular k_i is at most the number of marked vertices of tree i, not necessarily the number of distinct individual w-values. The choice of path partition is as in section 1.

### 2.1. Re-derived local resultant inequality

For a root p|5^m+1 and arbitrary integer q>=1, j_v>=0, set J=sum j_v, H=sum h_v, N_i=number of vertices in its tree. Define the Laurent recursion

`f_v(Z)=2^h_v 5^w_v Z^(-j_v) prod_child f_u(Z)-1`,
`P(Z)=Z^J f_root(Z)`, `T(Z)=Z^q+5^m`.

P is integral. Its expanded terms are indexed (before combining terms) by ancestor-closed ideals A, of the form +/-2^H_A 5^W_A Z^(J-J_A). Write E_A=qW_A-mJ_A, E_min=min_A E_A, E_max=max_A E_A. The determinant R of multiplication by P in Z[Z]/(T) is odd and nonzero: P mod 2 is +/-Z^J, and Z is a unit modulo Z^q+1. Evaluation at Z=1 modulo p gives p|R. In a determinant term with column s and selected row r, a monomial of degree J-J_A has contributed 5-exponent W_A+m(s+J-J_A-r)/q. Summing over the row permutation cancels the s-r terms, giving at least mJ+E_min>=0. Hence 5^(mJ+E_min)|R. Complex roots of T all have modulus 5^(m/q); the product formula and at most 2^N_i terms yield |R|<=2^(q(H+N_i)) 5^(mJ+E_max). Since p!=5,

`log_5 p <= (E_max-E_min)+q(H+N_i)log_5 2 < (E_max-E_min)+qH`.  (A)

The strict inequality follows from N_i<=H and 4<5. This is the earlier resultant/phase norm, with its determinant divisibility and nonvanishing given here for self-containment.

### 2.2. Marked-width approximation

Take any integer Q>=3. Pigeonhole on Q^k_i boxes for the k_i coordinates S_{P,j}/m modulo 1 gives 1<=q_i<=Q^k_i and integers within distance <1/Q of q_i S_{P,j}/m for every prefix. Zero residues are exact; if k_i=0 take q_i=1. Since Q>=3, these are the nearest integers; call them U_{P,j}. They are nondecreasing along a path because S is nondecreasing. Set j_v=U_{P,j}-U_{P,j-1}>=0. At unmarked vertices j_v=0. Then for every prefix the marked error q_i S_{P,j}-m U_{P,j} has absolute value <m/Q, or is zero. Its range has width at most 2m/Q per active path; unmarked prefix sums are nonnegative and at most the unmarked total of the tree. Since any ideal meets paths in prefixes, the width E_max-E_min is <=2B_i m/Q+q_i W_<T,i.

Applying (A) gives for ANY subset R of roots having k_i<=k0,

`sum_{p in R} log_5 p <= 2 B_R m/Q + Q^k0 (H_R+U_R)`,              (1)

where B_R is its sum of active marked path counts, H_R its dyadic row charge, and U_R its unmarked own-base charge. The empty subset is harmless. This is the explicit mass-local marked-width refinement of the previous general cumulative-basis bound. It allows arbitrary unmarked branching and depth.

For all roots choose Q=8t max(1,B). If m>=4t(c+U)Q^k, (1) gives L_root<=m/(2t)<=D/2, contradiction. Consequently for D>=2

`m < 4t(c+U) [8t max(1,B)]^k`.                                   (2)

Likewise choose Q=16t max(1,B). If D>=4 and m>=8t(c+U)Q^k0, the subset k_i<=k0 carries at most D/4 log_5 root mass by (1); the remaining trees carry >D/2. Thus the restriction is localized to mass-carrying trees, not just one global charge count. With T>=1, U<=(T-1)N<=(T-1)c, so c+U<=Tc. At bounded t and B, c<=C m^theta and T=ceil(m^delta), theta+delta<1, (2) forces k=Omega(log m); for any fixed kappa<(1-theta-delta)/log(16t max(1,B)), the same mass statement holds for k0=floor(kappa log m) as m grows with t,B uniformly bounded. Each such tree contains at least k_i marked vertices, at most B of which are leaves. In particular a root-to-leaf chain has at least ceil(k_i/max(1,B)) marked vertices, and at least that many minus one internal marked vertices. This is conditional quantitative growth, not an absolute bound on the R2 complexity.

## 3. Stronger result for a local odd quotient: parity protects a moving support marker

Take m,ell>=1 with m/ell odd integer >=3, and m an odd-quotient divisor of e (m|e, e/m odd). Let

`A=(5^m+1)/(5^ell+1)`, `D=m-ell`.

A is odd, 5-free, >1, and divides the five source. Thus there is a complete ordinary forest using its roots, disjoint from other packets. This includes any individual primitive prime-power packet d=q^j, m=b*q^j, ell=b*q^(j-1), and any grouped interval of an odd divisor chain. Its local dyadic charge is c=sum h_v>=1, with no direct 2 in A. Cancellation gives A F=2^c5^W, F<2. Since A<5^D and c>=1, W<D. Mark w_v>=T as above, with total R and width B, U=sum unmarked w_v. No bound on other packet charges is imposed.

Define an integral polynomial for each vertex, replacing 5^w by Y^w precisely at marked vertices and keeping it as the integer 5^w otherwise:

`P_v(Y)=2^h_v [Y^w_v if marked, else 5^w_v] prod_child P_u(Y)-1`.

Let P(Y)=prod_root P_v(Y). At Y=5, P(5)=A. Since each multiplier is even, P(Y) mod 2 equals 1, irrespective of marks. Its monomials arise from ancestor-closed ideals, and their exponents are sums of marked weights. Therefore `|supp(P)|<=I_T<=prod_i(1+r_i)`. The l1 norm obeys

`||P||_1 <= 2^(c+N) 5^U <= 4^c 5^U`

by induction, applying ||P_v||<=2^h_v 5^(unmarked w_v) prod ||P_child||+1<=twice the first term (integer, nonzero). P(5)>0 so all polynomials in that induction have norm>=1. Define

`G(Y)=(1+Y^ell)P(Y)-1`.

Then G(5)=5^m, deg G<=ell+W<m, and **G(Y) mod 2=Y^ell**. This is the crucial point: although the constant term can vanish or carry, EVERY truncated polynomial including the coefficient at ell has an odd, hence nonzero, value at 5. There is no charge for the magnitude of ell in the coefficient norm (it is a shift, not the constant 5^ell). Also

`||G||_1 <= 2||P||_1+1 < 5^(c+U+1)`.

List the nonzero exponents of G in [ell,m) as s_1=ell<s_2<...<s_j, and put s_{j+1}=m. For each i the value at 5 of the prefix through s_i is an odd nonzero integer divisible by 5^s_{i+1}, since the higher terms and G(5) are divisible by that number. Its absolute value is <=||G||_1 5^s_i. Thus every gap s_{i+1}-s_i < c+U+1. There are at most 2I_T such support positions (the added -1 has exponent 0<ell). Summing proves

`D < 2(c+U+1) I_T <= 2(cT+1) prod_i(1+r_i)`.

Equivalently, if B>=1,

**`D < 2(cT+1) (1+R/B)^B`.**                                     (3)

For B=0 the product is 1 and `D < 2(cT+1)`. This is a power-type bound for fixed marked width; it is stronger than the exponential-in-k bound of section 2 in the prime-power case. The full-source support-gap method was already known; the moving parity marker Y^ell is what supplies nonvanishing prefixes here for a LOCAL odd quotient without adding ell to the norm budget.

### 3.1. Consequences at a prime-power packet and arbitrary sparse exponent

For d=q^j, D=m(1-1/q)>=2m/3. If B<=B0 fixed and T=1, R<=N<=c implies

`D < 2(c+1)^(B0+1)`, hence `c+1 > (D/2)^(1/(B0+1))`.            (4)

The bound is local and needs neither bounded total leaves nor bounded other source charges. If c<=C m^theta, T=ceil(m^delta), theta,delta>=0, theta+delta<1, and B<=B0 with B0>=1, then for sufficiently large m, B cannot be 0; (3) gives

`R > B [(D/(2(cT+1)))^(1/B)-1]`, in particular
`R >= (D/(2(cT+1)))^(1/B0)-1 = Omega(m^((1-theta-delta)/B0))`.

At least R-B0 actual internal exceptional vertices have w_v>=T; one active downward path contains >=ceil(R/B0) marks. Thus with bounded high-charge width, the required high-charge complexity grows polynomially, not merely logarithmically. In particular at T=1, c=O(m^theta) with theta<1/(B0+1) is excluded for large m.

For any e with an odd prime divisor q, use m=e, ell=e/q; D>=2e/3, so the result applies even when the odd exponent has several distinct prime factors (the interval contains several primitive packets). In literal H2, e>=41 and 8 does not divide e guarantee an odd prime divisor. If L<=L0 in R2.H2, then B<=L0. Since X=v5(2^a+1)+sum_{D2}w and C5=1+sum_{D5}h satisfy 1<2^C5/5^X<2, local c<=C5<1+X log_2 5. Thus any such e-escape with bounded L has X+1 >= const(L0) e^(1/(L0+1)). This global-scale order is related to the earlier full-source support-count theorem, and is not a new absolute e bound. In contrast (3) applies individually to each disjoint quotient interval, with its own c, U, B, R and no dependence on other intervals. Taking disjoint odd-divisor chain intervals allows their necessary local charges to be summed. Bounded e with a escaping and unrestricted growth of width or transfer remain open.

## 4. Moving odd repeated bases: general Erdős 1052 extension

Let n be any unitary perfect number, S={2} union the repeated odd prime bases. Ordinary primes are the remaining bases, odd and exponent one. Select any repeated odd base beta, exponent e_beta, and odd quotient A=(beta^m+1)/(beta^ell+1) dividing its source by the preceding divisibility conditions. Direct factors of A in S other than beta are allowed to repeat; assign them to a direct constant C0. All ordinary roots and descendants have unique supply. At every ordinary vertex write `p_v+1=beta^w_v M_v prod_child p_u`, with M_v an even integer supported on S minus {beta}. Let `C=C0 prod_v M_v` (total foreign charge product); N<=log_2 C. Q=A>1 is odd and prime to beta, C>=2: either there is an ordinary root with an even successor, or A consists wholly of other repeated bases. Exact cancellation gives A F=C beta^W, F<2; hence W<D.

Use the same polynomial P, multiplying root polynomials by the direct odd constant C0. P mod2=1 and P(beta)=A. Norm <=2^N C beta^U <=C^2 beta^U. The parity marker G(Y)=(1+Y^ell)P(Y)-1 still gives G(beta)=beta^m, deg G<m, G mod2=Y^ell, and `||G||<beta*C^2 beta^U` for beta>=3. Identical protected-prefix argument yields

**`D < 2(2 log_beta C + U + 1) I_T`**.                           (5)

No fixed number or values of foreign repeated bases, depth, branch count or unmarked charge premise. This is not a finiteness theorem, since C and the number/width of marks can increase. The parity step requires odd beta; it is not asserted for beta=2.

## 5. Verification and limitations

The exact check.py exercises the selected path cover and exhaustive small ideals/antichains, integer nearest rounding and phase-width bounds, sparse polynomial support and coefficient norms, protected prefix divisibilities for actual locally admissible small five-source quotients and synthetic odd-base identities, and actual root multiplication determinants. It also verifies the five classical UPN balances. The two locally admissible quotient forests are local arithmetic fixtures; they need not extend to full UPNs. Finite checks do not constitute the proof of any infinite assertion. No claim of world-priority, full archive review, or official child closure. Current public status sources: https://openproofnetwork.org/problems/erdos-1052/ and https://isitsolved.com/erdos/1052 list the conjecture open; direct https://www.erdosproblems.com/1052 retrieval failed. Official re-read 429 and storage-policy stop are recorded above. Retain compact manuscript and replay locally; no write to the research repository in this turn.
