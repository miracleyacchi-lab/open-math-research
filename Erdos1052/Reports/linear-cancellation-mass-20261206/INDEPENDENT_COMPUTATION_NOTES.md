# Independent proof audit: linear saturation and a global forest count

2026-12-06 JST. Prepared for the ongoing Erdős #1052 investigation. All logarithms are natural. The statements below are elementary consequences of the exact ordinary forest and the previously proved Boolean cut collision identity. They do not establish H2 or an absolute bound for the source exponent.

## 1. Definitions and previously checked input

Let S be a finite complete rooted forest. Each vertex has an odd integer label p > 1, and its row is

\[
p+1=M_p\prod_{q\text{ child of }p}q,
\qquad M_p=2^{h_p}5^{w_p},\quad h_p\ge1,\ w_p\ge0.
\]

The actual application has distinct ordinary prime labels outside {2,5}. The forest count in Section 3 needs only the displayed complete rows and even M_p >= 2. Define

\[
V_p=\prod_{v\in T_p}M_v,
\qquad V(S)=\prod_{v\in S}M_v,
\qquad B=\log V(S).
\]

Telescoping gives

\[
V_p=p\prod_{v\in T_p}(1+1/v)>p.
\tag{1}
\]

For the exact E source of the previous report, an ancestor ideal A has complement I and frontier consisting of the roots of I. Its cancellation factor g_A divides the positive residual t, where gcd(t,10)=1. For r available frontier primes p_1,...,p_r, write A_J=A union {p_i:i in J}, N=2^r, and g_J=g_(A_J). The checked predecessor is [Boolean cut cancellation](../boolean-cut-cancellation-20261206/PROOF.md), Sections 1–4. Its input is:

* Adjacent g_J are coprime.
* On any two-coordinate face, the common divisor of the 00/11 diagonal divides p_i+p_j+1.
* On the same face, the common divisor of the 01/10 diagonal divides |p_i-p_j|.

These identities require no modular inversion of a frontier prime. In particular they also cover a modulus sharing a prime factor with a frontier label.

## 2. Exact saturation classification and the 3/8 gap

Fix any integer m > 1 dividing t and define

\[
\mathcal C_m=\{J\subseteq[r]:m\mid g_J\}.
\]

It is an independent set of the r-dimensional hypercube, hence has size at most N/2.

**Lemma 2.1.** Every independent set of size N/2 in the r-dimensional hypercube is one of its two parity classes.

Indeed, there are rN/2 edges in total. A size-N/2 independent set is incident to rN/2 different edges, so every edge has one endpoint in that set. Its complement is also independent. Since the hypercube is connected, this is its unique bipartition, up to interchange.

**Theorem 2.2.** Assume r >= 3. If |C_m|=N/2, then

\[
m\mid 2p_i+1\qquad(1\le i\le r).
\tag{2}
\]

For any pair i,j, choose a third coordinate k. In one face with variable coordinates i,j, the supported parity class contains the 00/11 diagonal; changing the fixed k-coordinate gives a face containing the 01/10 diagonal. The collision identities therefore give both

\[
m\mid p_i+p_j+1,\qquad m\mid p_i-p_j.
\]

Adding these two expressions proves (2).

Conversely, suppose (2) holds and C_m is nonempty. Every p_i and p_i+1 is a unit modulo m, and

\[
(p_i+1)/p_i\equiv-1\pmod m.
\]

The identity from the previous report is M_J delta_J = V-R F_J, with M_J a 2,5-unit. Since m divides t, the residual identity implies m|g_J if and only if m|delta_J. Thus the supported subsets have exactly one parity: if J_0 is supported, V congruent R(-1)^|J_0| modulo m, and the opposite parity would require m|2V, impossible since gcd(m,10)=1. Consequently |C_m|=N/2. The nonempty-support condition is essential; linear frontier congruences alone need not produce cancellation.

**Corollary 2.3 (uniform gap).** If r >= 3 and at least one p_i fails (2), then

\[
|\mathcal C_m|\le 3N/8.
\tag{3}
\]

Choose a triple of coordinates including the failing index, and partition the cube into its three-dimensional faces. Four supported vertices in any such face would be a parity class, and the preceding proof would force all three linear congruences. Thus every face has at most three supported vertices. Combining (3) with the converse above shows that the only possible density strictly greater than 3/8 is precisely 1/2.

The r >= 3 condition is necessary for this argument. A two-dimensional supported diagonal does not force both diagonal congruences; r=1 and r=2 must not be included in subsequent global exceptional-cut counts.

### 2.4. Valuation-layer consequence

For r >= 3 put

\[
E_{ij}=\operatorname{lcm}(|p_i-p_j|,p_i+p_j+1),
\quad c_Q=\gcd(t,\gcd_{i<j}E_{ij}),
\quad c_L=\gcd(t,\gcd_i(2p_i+1)).
\]

Because t is odd, c_L divides every difference p_i-p_j and every sum p_i+p_j+1. Hence c_L|c_Q. At a prime-power level m=ell^s|t, the capacities are:

\[
|\mathcal C_{\ell^s}|\le
\begin{cases}
N/2,&s\le v_\ell(c_L),\\
3N/8,&v_\ell(c_L)<s\le v_\ell(c_Q),\\
N/4,&s>v_\ell(c_Q).
\end{cases}
\]

For the last bound, some pair i,j has ell^s not dividing E_ij. Each corresponding two-dimensional face can then contain at most one supported vertex. Summing these capacities over prime-power levels proves

\[
\boxed{\prod_Jg_J\mid
t^{N/4}c_Q^{N/8}c_L^{N/8}.}
\tag{4}
\]

The exponents are integers because r >= 3. This strengthens the earlier t^(N/4)c_Q^(N/4) bound, but remains a cancellation bound rather than an upper bound on reduced heights.

## 3. A global count of all linearly marked vertices

Fix any odd integer m >= 5; it need not divide t and need not be a prime power. Let

\[
Z_m=\{p\in S:m\mid2p+1\},\qquad K_m=|Z_m|.
\]

Connect each marked vertex to its nearest strict marked ancestor when one exists. This makes a compressed forest on Z_m. Let rho_m be its number of roots, and U,L,D its numbers of vertices with respectively one, zero, and at least two compressed children.

**Theorem 3.1.** If Z_m is nonempty, then

\[
\boxed{(K_m+\rho_m)\log((m-1)/2)<2B.}
\tag{5}
\]

In particular K_m log((m-1)/2)<2B. For Z_m empty, the latter can be stated with a non-strict inequality, including the empty forest.

### 3.2. Affine path calculation

Let marked p be an ancestor of marked q, and write their original path p=p_0,p_1,...,p_l=q, l>=1. Define

\[
C_i=M_{p_i}\prod_{z\text{ child of }p_i,\ z\ne p_{i+1}}z.
\]

Each C_i is an even integer at least 2, and p_i=C_i p_(i+1)-1. Composition gives

\[
p=Aq-D_0,\qquad A=\prod_{i=0}^{l-1}C_i,
\qquad 1\le D_0\le A-1.
\]

For example D_0=1+C_0+C_0C_1+...+C_0...C_(l-2). The upper bound follows immediately by induction using C_i>=2. The exact identity with the required sign is

\[
2p+1=A(2q+1)-(A+2D_0-1).
\tag{6}
\]

Since p,q are marked, m divides the positive integer A+2D_0-1. Its upper bound is 3A-3, so

\[
A>m/3.
\tag{7}
\]

For subtree masses, repeated use of V_z>z for the side subtrees gives

\[
\frac{V_p}{V_q}
=\prod_{i=0}^{l-1}\left(M_{p_i}
\prod_{z\text{ side child}}V_z\right)
\ge\prod_{i=0}^{l-1}C_i=A>m/3.
\tag{8}
\]

### 3.3. Disjoint charging on the compressed forest

At a marked vertex p define

\[
Q_p=\log V_p-\sum_{q\text{ compressed child of }p}\log V_q.
\]

Compressed-child subtrees are disjoint, so Q_p>=0. Telescoping over the compressed forest, whose root subtrees are also disjoint, gives

\[
\sum_{p\in Z_m}Q_p
=\sum_{p\text{ compressed root}}\log V_p\le B.
\tag{9}
\]

At a compressed unary vertex, (8) gives Q_p>log(m/3). At a compressed leaf, (1) and the positive divisibility m|2p+1 give

\[
Q_p=\log V_p>\log p\ge\log((m-1)/2).
\]

Since m>=5,

\[
\log(m/3)\ge\tfrac12\log((m-1)/2),
\]

as 2m^2-9m+9=(2m-3)(m-3)>=0. There is at least one compressed leaf, so the charging inequality is strict:

\[
B>\left(U/2+L\right)\log((m-1)/2).
\tag{10}
\]

Finally the compressed forest has K_m-rho_m edges. Counting outdegrees gives D<=L-rho_m, and therefore

\[
K_m+\rho_m=U+L+D+\rho_m\le U+2L.
\]

Together with (10) this proves (5). Equivalently, the exact integer inequality is

\[
\left(\frac{m-1}{2}\right)^{K_m+\rho_m}<V(S)^2.
\tag{11}
\]

No bound on the original number of leaves, depth, branching, source transfer, or residual size was assumed. The original forest may have an arbitrary number of unmarked vertices between marked vertices.

### 3.4. Stronger root-product form, independently checked

Write R_0 for the product of the original forest root labels, and put F=(m-1)/2>=2. The parent investigation strengthened (5) to

\[
\boxed{F^{K_m+\rho_m}\le R_0^2.}
\tag{11a}
\]

Here is an independent proof. Every row satisfies p>=product(child labels). Replacing a vertex by its children cannot increase the product; therefore the product of any descendant antichain of p is at most p, and the product of the compressed marked roots is at most R_0. Consequently the nonnegative charges

\[
Q'_p=\log p-\sum_{q\text{ compressed child of }p}\log q
\]

sum to at most log R_0. A compressed leaf has p>=F, so contributes at least log F. For a compressed unary edge, the earlier affine calculation gives

\[
A\ge(m+3)/3=(2F+4)/3,\quad q\ge F,\quad D_0\le A-1.
\]

It follows that

\[
\frac pq=A-\frac{D_0}{q}
\ge A-\frac{A-1}{F}
\ge\frac{2F+2-1/F}{3}
>\frac{2F+1}{3}\ge\sqrt F.
\]

The final comparison is 2F+1-3sqrt(F)=(sqrt(F)-1)(2sqrt(F)-1)>=0. Thus a unary vertex contributes more than (log F)/2. Summing and using K_m+rho_m<=U+2L proves (11a). Non-strict inequality is necessary: for a singleton original root p and m=2p+1, equality holds. This proof again requires only complete rows with even multipliers and labels >1, not primality or F(S)<2.

For an exact source, R_0 divides beta^n+1=Q. Since F^3>=m for every odd m>=5, m>=Q^delta gives

\[
K_m+\rho_m\le6/\delta.
\tag{11b}
\]

For the actual cancellation moduli, gcd(m,10)=1 and m>=5 imply m>=7. Then F^2>=m, giving the sharper bound 4/delta. Either constant is unconditional within its stated modulus range.

### 3.5. A zero region from three distinct marked frontier labels

Suppose at least three distinct labels in an antichain are marked modulo m>=5. Sorted marked labels obey p_i>=F+(i-1)m. The first three have product at least

\[
\frac{(m-1)(3m-1)(5m-1)}8>m^3.
\]

After subtracting 8m^3 the numerator is 7m^3-23m^2+9m-1, which is positive for m>=5 because 7m-23>=12. Every further factor is greater than m. Thus an r-element marked antichain with r>=3 has product greater than m^r; its product is at most R_0. In particular

\[
m^r<R_0\le Q.
\tag{11c}
\]

There are no saturated full-frontier cuts with r>=3 at a modulus m>=Q^(1/3). This is an exact zero conclusion, not just an asymptotic count. Moreover (11c) applies whenever c_L>=5 with m=c_L, even when the support is empty, because the definition of c_L already makes every frontier label marked.

### 3.6. Prime-power control of the quadratic exception

Let m=ell^s>=5 be a prime power dividing c_Q. For every pair i,j, divisibility of the lcm E_ij by a prime power means

\[
p_i\equiv p_j\pmod m
\quad\text{or}\quad p_i+p_j+1\equiv0\pmod m.
\]

Fixing i=1 shows that all r distinct frontier labels lie in at most two residue classes x and -x-1 modulo m. At most two labels can be less than m. If there are two, they have sum m-1 and each is at least 3; their product is at least 3(m-4)>m for m>=7. For m=5 two labels at least 3 cannot have sum 4, so that case is absent. If zero or one label is below m, the estimate is immediate. In all cases, for r>=3,

\[
\boxed{m^{r-1}<\prod_i p_i\le R_0\le Q.}
\tag{11d}
\]

Thus, at every prime-power level m|t with m>=5 and m^(r-1)>=Q, m does not divide c_Q and the supported fraction is at most 1/4. For r=3 this applies above Q^(1/2), complementing the linear 3/8 bound above Q^(1/3). The argument applies separately to each prime-power divisor of c_Q. It must not be applied to the entire composite integer c_Q: different prime powers can select different alternatives in the pairwise congruences.

## 4. Consequences for all ancestor cuts of one exact source

For the exact source (beta,gamma,n)=(2,5,a) or (5,2,e), the previous definitions give d=n-H(S)>=1 and

\[
1<\gamma^k/\beta^d<2,\qquad
t=\gamma^k-\beta^d<\beta^d\le\beta^n,
\]
\[
B=H(S)\log\beta+W(S)\log\gamma
<n\log\beta+\log2.
\tag{12}
\]

Thus every m>=5 satisfies

\[
K_m<\frac{2(n\log\beta+\log2)}{\log((m-1)/2)}.
\tag{13}
\]

### 4.1. Fixed-modulus count over all ideals

For an ancestor ideal A, now use its **entire** frontier B(A), of size r(A). When r(A)>=3, call A saturated at m if more than 3/8 of the full-frontier Boolean family have cancellation divisible by m. By Section 2 this is equivalent to exactly half, and every vertex of B(A) belongs to Z_m.

The map A -> B(A) is injective: the complement S minus A is exactly the disjoint union of the complete subtrees rooted at the frontier. Hence

\[
\boxed{\#\{A:r(A)\ge3,\ A\text{ saturated at }m\}
\le\#\{\text{antichains of }Z_m\}\le2^{K_m}.}
\tag{14}
\]

This is over every ancestor ideal, not only one linear extension or one sequence of cuts. It is essential to use the entire frontier here. Saturation of an arbitrarily selected subcube does not put all frontier vertices in Z_m and does not imply (14).

If m>=beta^(delta n) with fixed delta>0, (13) makes K_m bounded independently of n. More explicitly, whenever delta n log(beta)>log3,

\[
K_m<\frac{2(n\log\beta+\log2)}{\delta n\log\beta-\log3}.
\]

The right side tends to 2/delta. Thus (14) gives a bound depending only on delta for sufficiently large n.

Using the stronger root-product form gives the cleaner finite statement: if Q=beta^n+1, m>=Q^delta, and m>=5, then the right side of (14) is at most 2^(6/delta), or 2^(4/delta) for an actual cancellation modulus. Integer rounding and the positive number of compressed roots improve these displayed bounds. If delta>=1/3, Section 3.5 makes the exceptional set empty.

### 4.2. Simultaneous count over all large prime-power levels

Let M>=5 be a real threshold. For every prime ell dividing t for which ell^(v_ell(t))>=M, choose the smallest power

\[
m_\ell=\ell^{s_\ell}\ge M.
\]

These m_ell are pairwise coprime and their product divides t. Their number is therefore at most log(t)/log(M). Saturation at any ell-power >=M implies saturation at m_ell (or simply puts all frontier vertices in Z_(m_ell)). Apply (13)–(14) and take a union bound:

\[
\boxed{\#\{A:r(A)\ge3,\ A\text{ saturated at some }
\ell^s\mid t,\ \ell^s\ge M\}
\le\frac{\log t}{\log M}
\,2^{\,2B/\log((M-1)/2)}.}
\tag{15}
\]

If no qualifying prime exists, the set is empty. With M=beta^(delta n), the number of qualifying primes is strictly less than 1/delta by t<beta^n, and the exponential factor is bounded solely in terms of delta for sufficiently large n. Thus only a bounded number of all source ideals can be saturated at any such large prime-power level. This removes the need to fix a single modulus in advance.

In the root-product normalization M=Q^delta>=5, the same argument directly gives the uniform bound delta^(-1) 2^(6/delta), or delta^(-1) 2^(4/delta) for actual cancellation moduli, without an asymptotic qualification. For delta>=1/3 the number is zero.

### 4.3. Independent finite verification completed

The standard-library-only script [independent_check.py](independent_check.py) and [its JSON output](independent_check.json) were executed independently of the primary audit. No primary or prior audit was imported. Final script SHA256: `ff34dd627790c406c25eabe637914792d3c3ea897bf5b07575c02abd793ab959`. Python 3.12.16; PASS.

The run checked 17,212 exact root-product inequalities, 618 compressed unary affine paths, 945 three-factor cancellation divisibilities (36 strict improvements over the preceding two-factor bound), 2,952 support classifications, and 865 all-ideal counts. Fixtures include 180 complete prime trees, 841 disjoint pairs of complete prime trees, 240 relaxed integer-labelled forests, 7 locally admissible source closures, and 3 known exact E controls outside H2. Counts overlap. The positive saturated three-cube at (beta,d,k)=(2,27,12), frontier (3,31,199), modulus 7 was included; it yielded one nonempty saturated-base family. Width/depth limits apply only to finite enumeration, not to any theorem hypothesis. These finite checks do not prove the universal statements.

The final run also checked 41 quadratic prime-power instances of (11d). It implemented the source-Q implication for m^(r-1)>=Q, but the seven actual local source fixtures contain zero levels at that threshold; the JSON records this zero explicitly. The nonempty relaxed saturation fixture has support masks 1,2,4,7 and cancellation factors (1,7,7,1,7,1,1,109922897), so the saturation classification has a positive finite control.

## 5. Independent confirmation of the alternative chain calculation

This is supplementary; (14) has the stronger scope of all ideals. At a saturated full-frontier cut, the modular product of all frontier labels and the existence of a supported subset give

\[
2^{H_2(I)+r}5^{H_5(I)}\equiv\pm1\pmod m.
\]

Along a chain removing one vertex at a time, put x=H_2(I)+r, y=H_5(I). A row of dyadic charge h, five-charge w, and d children changes x by d-1-h and y by -w. Summed over a full source chain, the weighted total variation is at most

\[
(H_2(S)+2|S|)\log2+H_5(S)\log5\le3B.
\]

For two different high-state coordinate pairs, clear the monomial ratio to coprime A_0/B_0. Then m divides A_0-B_0 or A_0+B_0; a nonzero difference is guaranteed by unique factorization. With weighted distance D, A_0B_0=exp(D), and A_0+B_0<=A_0B_0+1. Thus D>=log(m-1).

For repeated occurrences of the same coordinate pair, the spent dyadic charge equals the increase in frontier size and is at least the number of steps. Each saturated frontier label is >=(m-1)/2; disjoint subtree masses give r log((m-1)/2)<B. The number of repetitions in one constant-coordinate block is consequently at most 1+B/log((m-1)/2). The number of coordinate-change blocks is at most 1+3B/log(m-1). This verifies the bound

\[
\#\{\text{saturated cuts on a chain}\}
\le\left(1+\frac{3B}{\log(m-1)}\right)
\left(1+\frac{B}{\log((m-1)/2)}\right).
\]

## 6. Scope and remaining obstruction

The new bound is an upper bound on a specific global arithmetic class: all vertices with m|2p+1, and hence all fully saturated frontier states at sufficiently large prime-power levels. It is not merely a lower bound on reduced residual heights. However, none of the arguments proves that an arbitrary large exact source must visit a saturated state. Density at most 3/8 can persist; small prime-power levels, large reduced heights, and nonsaturated cancellation remain possible. The proof therefore supplies no absolute upper bound for a, e, or the cross-transfer X, and does not prove H2 or Erdős #1052.

The joint-charge-elimination theorem from earlier work could be combined with the bounded marked set in its stated hypotheses. Such a corollary would depend on that prior analytic theorem and should be cited as inherited, not silently included in the elementary proof above.
