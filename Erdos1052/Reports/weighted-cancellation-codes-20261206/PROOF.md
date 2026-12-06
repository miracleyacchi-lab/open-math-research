# Cancellation over all cuts in a frontier: weighted separation and a vanishing mean exponent

2026-12-06 JST. **M: paper proof with independent mathematical review. C: exact finite checks in the companion files. Original H2 and Erdős #1052 remain OPEN. No new Lean kernel acceptance.**

Start main `7440a70fbb9656d64db3d591ee634fc4fddc0a62`; ledger blob `e08adf0fce37c935ca0d21f16102ec6ec13964a0`. Immediate predecessor: [linear cancellation mass](../linear-cancellation-mass-20261206/PROOF.md), report commit `5734c5746396714d752cb7786a12d40f09e25085`, proof blob `921d3fb1efa24689548bb95d45e84e6fe69c5a1b`. The earlier [Boolean cancellation proof](../boolean-cut-cancellation-20261206/PROOF.md) supplies the two-cut gcd identity; that identity and its hypotheses are reproduced here.

The main new aggregate bound controls the **whole cancellation factor**, including products of many small prime powers. For any r independently removable frontier roots and their 2^r cuts,

\[
\left(\prod_B g_B\right)^{1/2^r}\le Q^{\varepsilon_r},
\qquad
\varepsilon_r=\min_{1\le k\le r}
\left(2^{-k}+\frac{k(2^k-2)}{4r}\right)\longrightarrow0.
\tag{A}
\]

No height, transfer, width or exponent bound is assumed. Quantitative bounds for individual large-cancellation families follow. These do not establish a small residual, a favourable packing block, or a contradiction to H2.

## 1. Exact setting and residual definitions

Assume a,e>=1 and a finite set P of distinct primes outside {2,5} satisfy

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]

This is the restricted class in which only 5 may have repeated odd-prime exponent. The original H2 adds e>=41 and congruence exclusions. It includes both parities of e: its condition is `Odd e -> e % 6 = 1`, not `Odd e`. The archived exact declaration is [target_H2.txt](../../Research/legacy/phase9/target_H2.txt), text blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`, based on Lean source blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`.

By ordinary-prime valuations in (E), every ordinary prime has one supplier and multiplicity one. Children decrease. Thus the ordinary dependencies split into two disjoint complete source forests. Choose either

\[
(\beta,\gamma,n)=(2,5,a)\quad\hbox{or}\quad(5,2,e),
\qquad Q=\beta^n+1.
\]

Let S be that forest. Its ordinary root product R_0 satisfies Q=gamma^c R_0, where c=v_gamma(Q). Each vertex obeys

\[
p+1=M_p\prod_{q\text{ child of }p}q,
\qquad M_p=\beta^{b_p}\gamma^{c_p}\ge2.
\]

Put H(J)=sum_(p in J)b_p, W(J)=sum_(p in J)c_p and F(J)=product_(p in J)(p+1)/p. Define

\[
d=n-H(S),\qquad k_*=c+W(S),\qquad
t=\gamma^{k_*}-\beta^d.
\]

The two source ratios multiply to 2 and each exceeds 1. Hence

\[
1<\gamma^{k_*}/\beta^d<2,\quad d,k_*\ge1,
\quad \gcd(t,10)=1,\quad1\le t<\beta^d\le\beta^n<Q.
\tag{1}
\]

Also

\[
F(S)=\frac{\beta^{H(S)}\gamma^{k_*}}Q
=1+\frac{\beta^{H(S)}t-1}{Q}<2.
\tag{2}
\]

An ancestor ideal A contains the ancestors of all its vertices. Its complement I=S minus A is a union of complete descendant trees. Put h=H(I), w=W(I), R=product of its roots, V=beta^h gamma^w, and

\[
\Delta_A=V-R,\qquad
u_A=\gamma^{k_*-w}R-\beta^{d+h},\qquad
g_A=\gcd(u_A,\Delta_A).
\]

Then Delta_A>=0, u_A>0 and

\[
u_A+\gamma^{k_*-w}\Delta_A=\beta^h t,
\qquad g_A=\gcd(t,\Delta_A)\mid t.\tag{3}
\]

The uncut actual source has u_empty=1 and g_empty=1. The empty complement has Delta=0 and g=t. These boundary cases are not interchanged.

Fix any r>=1 distinct available roots p_1,...,p_r at A. They may be all the frontier or a selected subset. Let

\[
R_F=\prod_{i=1}^r p_i,\qquad
P_J=\prod_{i\in J}p_i,\qquad
F_J=\prod_{i\in J}\frac{p_i+1}{p_i}.
\]

Removing p and promoting its children multiplies the frontier product by (p+1)/(M_p p)<1. Therefore every frontier is an antichain with product at most R_0, and

\[
R_F\le R_0\le Q.\tag{4}
\]

For B subseteq [r], set A_B=A union {p_i:i in B}, and abbreviate g_B=g_(A_B). These are the N=2^r **one-step Boolean choices**; descendants exposed by a removal are not also removed in the same choice.

Writing mu_B=product_(i in B)M_(p_i), exact root replacement gives

\[
\mu_B\Delta_{A_B}=V-RF_B.
\tag{5}
\]

If F_B/F_C=a/b in lowest positive terms, (5) and gcd(g_B,V)=1 imply

\[
\gcd(g_B,g_C)\mid D(B,C):=|a-b|.\tag{6}
\]

Indeed a common divisor divides b(V-RF_B)-a(V-RF_C)=(b-a)V. This avoids any inverse of an ordinary prime. At Hamming distance one D(B,C)=1, so adjacent cancellation factors are coprime.

## 2. Arithmetic separation by the product of changed roots

Let B!=C, U=B minus C and Z=C minus B. The positive rational products F_U and F_Z are different. To see this, a hypothetical equality after cross multiplication would place the largest prime in U union Z on one denominator side; it cannot divide any numerator q+1 from the smaller odd primes on the opposite side. Thus D(B,C)>0.

The absolute difference of the unreduced numerator and denominator is the positive integer

\[
E(B,C)=P_{B\triangle C}|F_U-F_Z|.
\]

Reduction can only decrease this difference. Since 1<=F_U,F_Z<2,

\[
\boxed{1\le D(B,C)\le E(B,C)<P_{B\triangle C}.}\tag{7}
\]

This turns the old gcd-divisibility statement into an actual upper bound for its collision integer. No assumption that a previously defined exceptional modulus is small is used.

There is a stronger source-sensitive form. Since r>=1 the source is nonempty; define its exact excess

\[
\alpha=F(S)-1=\frac{\beta^{H(S)}t-1}{Q},
\qquad 0<\alpha<\frac t{\beta^d}<1.
\tag{8}
\]

For x,y>=1, |x-y|<=xy-1. The sets U,Z are disjoint, so

\[
|F_U-F_Z|\le F_{U\cup Z}-1\le\alpha.
\]

Consequently

\[
\boxed{D(B,C)\le\alpha P_{B\triangle C}
<\frac t{\beta^d}P_{B\triangle C}.}\tag{9}
\]

The first sign is non-strict; the second is strict because of the exact source correction in (2). In particular F(S) must not be replaced by gamma^(k_*)/beta^d as an equality.

Equations (6)-(7) imply two useful separation statements:

\[
m\mid g_B,g_C,\ m>1\quad\Longrightarrow\quad
P_{B\triangle C}>m,\tag{10}
\]
\[
\boxed{g_Bg_C
=\operatorname{lcm}(g_B,g_C)\gcd(g_B,g_C)
\le tD(B,C)<tP_{B\triangle C}.}\tag{11}
\]

The second statement does not require g_B and g_C to have a prescribed common prime factor. With (9), their stronger versions are

\[
P_{B\triangle C}>\frac{\beta^d m}{t},\qquad
\boxed{\beta^d g_Bg_C<t^2P_{B\triangle C}.}\tag{12}
\]

## 3. Main aggregate theorem: all factors, all cuts, arbitrary width

Order the selected roots increasingly and, for 1<=j<=r, put

\[
P_0=1,\qquad P_j=p_1\cdots p_j,\qquad L=2^j.
\]

Here j is the chosen number of coordinates, not a prime-power valuation index or the transfer k_*.

**Theorem 1.** For every 1<=j<=r,

\[
\boxed{
\left(\prod_{B\subseteq[r]}g_B\right)^{1/N}
\le t^{1/L}P_j^{(L-2)/4}.
}\tag{13}
\]

For j=1 this is the existing adjacent-pair bound sqrt(t). For j>=2 the coarse root-product inequality in (13) is strict. Most importantly, j is arbitrary; it is not fixed to two or three.

**Proof, gcd-product lemma.** If h_1,...,h_L all divide t, then

\[
\prod_{i=1}^L h_i\mid
t\prod_{i<q}\gcd(h_i,h_q).\tag{14}
\]

For a prime ell and each level <=v_ell(t), let z be the number of h_i divisible by that level. Its contribution on the left is z, while the right has 1+binom(z,2). The elementary inequality z<=1+binom(z,2), including z=0, proves (14) after summing levels. Equivalently one may replace t by lcm_i h_i.

Partition the r-cube into 2^(r-j)=N/L fibers by fixing all coordinates outside J={1,...,j}. In any one fiber (6) gives

\[
\prod_{B\text{ in fiber}}g_B\mid t\mathcal D_J,
\qquad
\mathcal D_J=\prod_{\{U,Z\}\subset 2^J, U\ne Z}D(U,Z).
\tag{15}
\]

The product is over unordered pairs. Outside coordinates cancel, so the same positive integer D_J works for every fiber. This is a product of collision integers, not their least common multiple.

Adjacent pairs have D=1. For each coordinate i in J, precisely L^2/4 unordered pairs differ in coordinate i, and L/2 of these pairs are adjacent. Hence i occurs in exactly L(L-2)/4 of the remaining symmetric differences. Applying (7) to those nonadjacent pairs yields

\[
\mathcal D_J\le P_j^{L(L-2)/4},\tag{16}
\]

with equality D_J=1 when j=1 and strict inequality in (16) when j>=2. Multiply (15) over all fibers. This also proves the stronger integer statement

\[
\boxed{\prod_Bg_B\mid(t\mathcal D_J)^{N/L}.}\tag{17}
\]

Now (16) gives (13). No factorization of t, per-prime truncation, or independence between the g_B is assumed.

### A source-only bound with an exponent tending to zero

The product of the j smallest roots satisfies P_j^r<=R_F^j. Combining this with (1), (4) and (13), define

\[
\varepsilon_r=
\min_{1\le j\le r}
\left\{2^{-j}+\frac{j(2^j-2)}{4r}\right\}.
\]

Then

\[
\boxed{
\frac1N\sum_B\log g_B\le\varepsilon_r\log Q,
\qquad
\left(\prod_Bg_B\right)^{1/N}\le Q^{\varepsilon_r}.}
\tag{18}
\]

Always epsilon_r<=1/2, by j=1. Moreover, for r>=16,

\[
\boxed{\varepsilon_r<\frac54
\sqrt{\frac{\log_2 r}{r}}.}\tag{19}
\]

For completeness set b=log_2(r)>=4 and choose j=floor((1/2)log_2(r/b))+1. Then 1<=j<=b/2<=r, 2^j<=2 sqrt(r/b), and 2^(-j)<sqrt(b/r). The second summand in epsilon is at most j 2^j/(4r)<=sqrt(b/r)/4. Their sum gives (19). Thus epsilon_r tends to zero without any bound on n or a relation requiring r to grow with n.

**Corollary 1 (every positive cancellation threshold).** For every theta>0,

\[
\boxed{
\frac{\#\{B:g_B\ge Q^\theta\}}{2^r}
\le\min\left(1,\frac{\varepsilon_r}{\theta}\right).}
\tag{20}
\]

Each selected logarithm is at least theta log Q, and every other log g_B is nonnegative, so (20) follows directly from (18). This controls the whole g_B even if all of its prime-power factors are individually small. For each fixed theta>0 the upper density tends to zero as r tends to infinity. It is not a bound on the total number of all ancestor ideals or a proof that r itself is bounded.

### Exponential tails for every positive threshold

The same gcd-product lemma gives more than the logarithmic mean estimate. For any s>=2 distinct cuts in one j-coordinate fiber, multiply (6) over its unordered pairs and use (14). The pair-incidence count from (27), which needs no distance hypothesis for its upper half, gives

\[
\prod_{a=1}^s g_{B_a}
\le t\prod_{a<b}D(B_a,B_b)
<tP_j^{\lfloor s^2/4\rfloor}.
\tag{20a}
\]

If all s factors are >=Q^theta, then, using t<Q and P_j<=Q^(j/r),

\[
Q^{s\theta}<Q^{1+(j/r)\lfloor s^2/4\rfloor}.
\]

Thus s such cuts are impossible whenever s theta>=1+(j/r)floor(s^2/4). This conclusion is also automatic if the fiber itself has fewer than s vertices.

For any 0<theta<1 choose

\[
s=\lceil2/\theta\rceil,\qquad f=\lfloor s^2/4\rfloor,
\qquad j=\left\lfloor\frac{r(s\theta-1)}f\right\rfloor.
\]

Here s>=3, 0<(s theta-1)/f<1, and 0<=j<=r. Partitioning into the 2^(r-j) fibers proves

\[
\boxed{
\frac{\#\{B:g_B\ge Q^\theta\}}{2^r}
\le\min\{1,(s-1)2^{-j}\}.}\tag{20b}
\]

The case j=0 simply gives a trivial bound and is intentionally included. For every fixed 0<theta<1 the coefficient (s theta-1)/f is positive, so (20b) decays exponentially in r. For theta>=1 the family is empty because g_B<=t<Q. In particular,

\[
\frac{\#\{B:g_B\ge Q^{1/4}\}}{2^r}
\le\min\{1,7\cdot2^{-\lfloor r/16\rfloor}\},
\]
\[
\frac{\#\{B:g_B\ge Q^{1/2}\}}{2^r}
\le\min\{1,3\cdot2^{-\lfloor r/4\rfloor}\}.
\]

This result still makes no assumption about which prime factors form g_B. It can be combined with (20) and the more specialized bounds in Section 4 by taking the smaller upper bound.

### Optional exact-excess refinement

There are L(L-1-j)/2 nonadjacent unordered pairs in the j-cube. Retaining (9), rather than only (7), gives

\[
\boxed{
\left(\prod_Bg_B\right)^{1/N}
\le t^{1/L}\alpha^{(L-1-j)/2}P_j^{(L-2)/4}.}
\tag{21}
\]

For j=1 the alpha exponent is zero. This is an inequality with a positive rational alpha, not an integer divisibility assertion. The simpler universal bound (18) does not need this refinement.

## 4. Sharper counts for large cancellation by weighted binary packing

The following elementary counting lemma is useful in addition to the mean bound. Let C be any family of subsets of [r], and suppose, for some real mu>1,

\[
P_{B\triangle C}>\mu\quad\text{for distinct members }B,C.
\tag{22}
\]

The logarithms log p_i are positive coordinate weights. Thus (22) is a strict weighted Hamming-distance condition. The counting arguments below are proved here; the coding-theory sources are acknowledged in Section 7.

**Projection.** If J subseteq [r] has P_J<=mu, projection onto the coordinates outside J is injective. Otherwise two distinct members differ only within J, contradicting (22). Consequently

\[
|C|\le2^{r-|J|}.\tag{23}
\]

Put P_0=1 and take the largest j in {0,...,r} with P_j<=mu. This includes mu<p_1. If mu>=Q^delta, 0<delta<=1, then j>=floor(delta r), and

\[
|C|/2^r\le2^{-\lfloor\delta r\rfloor}.\tag{24}
\]

If mu>=R_F, all coordinates can be removed and |C|<=1.

**Weighted balls.** Define

\[
\mathcal B_\mu=\{J\subseteq[r]:P_J^2\le\mu\},
\qquad b_\mu=|\mathcal B_\mu|.
\]

The XOR translates B triangle B_mu for B in C are disjoint. An intersection would give B triangle C=J triangle K with P_(J triangle K)<=P_JP_K<=mu. Therefore

\[
\boxed{|C|\le\left\lfloor2^r/b_\mu\right\rfloor.}\tag{25}
\]

No equal-weight assumption is made. One must not replace b_mu by an ordinary binomial ball size without a justification. For example, with Omega=log R_F, a random j-subset has mean weight j Omega/r. Markov's inequality gives the valid bound

\[
b_\mu\ge
\sum_{j=0}^r
\max\left(0,1-\frac{2j\Omega}{r\log\mu}\right)\binom rj.
\tag{26}
\]

The j=0 term is 1. For positive j this counts the fraction of the layer at weight at most log(mu)/2; summing distinct layers is legitimate. This formula is not needed for the exact finite ball count (25).

**Exact weighted pair count (Plotkin argument).** Let s=|C|>=2 and let a_i count its members containing coordinate i. Multiplying (22) over all unordered pairs gives

\[
\boxed{
\mu^{\binom s2}
<\prod_{i=1}^r p_i^{a_i(s-a_i)}
\le R_F^{\lfloor s^2/4\rfloor}
\le Q^{\lfloor s^2/4\rfloor}.}
\tag{27}
\]

The integer floor is important. For s=2j-1 and s=2j, the ratio floor(s^2/4)/binom(s,2) equals j/(2j-1), decreasing with j>=2. Thus, for every integer j>=2,

\[
\boxed{\mu\ge Q^{j/(2j-1)}\quad\Longrightarrow\quad |C|\le2j-2.}\tag{28}
\]

For example mu>=Q^(2/3) gives at most two members, and mu>=Q^(3/5) gives at most four. If one discards the floor and uses mu>=Q^delta with delta>1/2, the weaker but convenient bound is s<2delta/(2delta-1). Statements involving binom(s,2) and a strict product inequality are used only for s>=2. The cases s=0,1 are separate.

### Apply the lemma to cancellation

Two different families meet (22):

| Family | Basic threshold mu | Stronger source threshold mu |
|---|---|---|
| C_m={B:m divides g_B}, m>1 dividing t | m | beta^d m/t |
| G_T={B:g_B>=T} | T^2/t, when >1 | beta^d T^2/t^2, when >1 |

This follows from (10)-(12). The second row does not fix a shared modulus or a prime-power support pattern. Thus the argument includes large g_B assembled from many different small factors.

For G_T, an extra bound |G_T|<=2^(r-1) follows from adjacent coprimality whenever T^2>t. This extra condition must not be omitted when only the strengthened threshold is >1. There is a real exact-E boundary example: the solution 87360 has beta=2 source 13->7, d=2,k_*=1,t=1. On the one-coordinate cube at root 13, both g values equal 1. With T=1 the stronger mu is 4>1, but the density is 1. Weighted separation still holds because 13>4; adjacency exclusion does not.

If T>=Q^theta with 1/2<theta<1, then T^2/t>Q^(2theta-1)>1 and T^2>t automatically. Hence

\[
\boxed{
\frac{|G_T|}{2^r}\le
\min\left(\frac12,2^{-\lfloor(2\theta-1)r\rfloor}\right).}
\tag{29}
\]

This exponential density estimate complements (20), which works for every theta>0. Equation (28) additionally gives, for every integer j>=2,

\[
\boxed{T\ge Q^{(3j-1)/(4j-2)}
\quad\Longrightarrow\quad |G_T|\le2j-2.}\tag{30}
\]

In particular T>=Q^(5/6) gives at most two cuts, and T>=Q^(4/5) gives at most four, regardless of r or n. These are bounds within any selected one-step Boolean family, including widths one and two. They are not counts over the entire lattice of ideals.

For completeness, multiplying (11) over any s>=2 selected cuts also yields the direct threshold-free inequality

\[
\left(\prod_{B\in C}g_B\right)^{s-1}
<t^{\binom s2}R_F^{\lfloor s^2/4\rfloor}.
\tag{31}
\]

Using (12) replaces t on the right by t^2/beta^d. This subset estimate and the all-fiber mean estimate (18) serve different purposes.

## 5. Why this still does not finish H2

The new statements give actual arithmetic upper bounds on all cancellation factors in aggregate. They do not prove that a hypothetical large solution requires many large g_B, that its frontier widths must be bounded, or that some needed residual product is small.

In particular, for the reduced height L_B=max(Delta_B/g_B,u_B/g_B), the previous exact identity gives

\[
L_B\ge\frac{tV_B}{2\gamma^{k_*}g_B}.
\]

Making g_B smaller raises this lower bound. One cannot infer a favourable low-height block from an upper bound on cancellation. The [private-coordinate packing report](https://github.com/miracleyacchi-lab/open-math-research/blob/7a3305b158384241478d3e47ed430ca7839164a0/Erdos1052/Reports/frontier-private-coordinates-20261206/PROOF.md) has conditional exponent bounds requiring protected moduli and small residual products; those hypotheses have not been established here.

There are also concrete scope obstructions, recorded in the companion notes:

- If all current frontier roots are consumed by the disjoint blocks, the reverse protected modulus is 1; the forward protected modulus is only the distinguished-prime smooth factor. At fixed transfer X this factor is bounded. Large ordinary protected roots would have to be left unconsumed by a separate argument.
- The empty complement has L=1, but it cannot be selected as one of r>=2 disjoint nonempty block extensions: the other blocks still remain in its complement.
- A one-branch cancellation return forces a large path multiplier, but multiple branches can return cheaply. The complete prime forest with roots (13,37,4999), rows 13->7,37->19 and leaf 4999, has m=17 dividing both reverse residuals before and after removing 13 and 37, although the smooth multiplier spent is only 4. It admits a positive relaxed transfer profile. It is not an actual source factorization or an H2 counterexample.
- A two-source relaxed prime-leaf model can obey the dual identities, t_2+t_5=2^Y and gcd(t_2,t_5)=1 while all nonempty-complement heights diverge. That model omits the actual source-root identities, including u_empty=1. It shows that those missing inputs cannot be silently discarded in an existence argument.

The cut distance argument uses an antichain of independent available roots with product <=Q. For arbitrary successive deep blocks along a chain, descendant roots can be used repeatedly in different block denominators. Their logarithms cannot simply be charged once to log R_0. No all-chain O_delta(1) return theorem is asserted.

## 6. Verification classification

The companion primary checker reuses the earlier source/prime-tree fixture builder, then checks the new rational collision bounds, all-fiber divisibility, mean bounds, large-g families, weighted projections/balls and exact pair counts. A separate standard-library implementation uses its own copied independent forest builders and does not import the primary or old primary audit. A third small checker verifies the obstruction models and the distinction from actual E.

Small actual local source closures are not assumed to complete to (E) or H2. The known exact-E controls (a,e)=(2,1),(6,1),(18,4) lie outside H2. Relaxed complete prime forests and abstract weighted codes are explicitly identified. Empty families, r=1,2, t=1, s<2, nonempty multi-point large-g families and the strengthened-threshold adjacency boundary are included. Some source-scale thresholds have no positive actual fixture in these small tests; zero counts are recorded rather than treated as positive coverage. Finite limits belong to the tests only, never to the general theorem.

The proofs above are paper mathematics, independently reviewed. No Lean/Lake runtime was available and no new kernel acceptance, official submission or progress percentage is claimed.

## 7. Prior work and sources

The arithmetic starting point is the archived [dual-residual proof](../dual-residual-ratios-20261206/PROOF.md), the [Boolean two-cut gcd proof](../boolean-cut-cancellation-20261206/PROOF.md), and the immediately preceding [root-product and density report](../linear-cancellation-mass-20261206/PROOF.md). The previous Hamming-radius theorem controlled common prime-power levels through least common multiples of collision integers. Here (17) uses their product and an arbitrary number of coordinates; selecting the smallest-root product gives epsilon_r->0. Equation (11) then handles differing prime-factor compositions in large g_B themselves. This is the precise difference checked against the prior ledger, not a claim of worldwide priority.

Projection, disjoint balls, and sums of pair distances are standard coding-theory methods. They are proved in the weighted form needed here, and are not claimed as new general coding bounds. Primary sources consulted:

1. R. W. Hamming, *Error Detecting and Error Correcting Codes*, Bell System Technical Journal 29(2), 147–160 (1950), [DOI 10.1002/j.1538-7305.1950.tb00463.x](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x). Publisher bibliographic page checked; no claim to have retrieved its full text in this continuation.
2. M. Plotkin, *Binary codes with specified minimum distance*, IRE Transactions on Information Theory 6(4), 445–450 (1960), [DOI 10.1109/TIT.1960.1057584](https://doi.org/10.1109/TIT.1960.1057584). IEEE publisher metadata/abstract checked; direct article opening was unavailable. The pair-count proof used here is fully supplied in (27).
3. R. C. Singleton, *Maximum Distance q-Nary Codes*, IEEE Transactions on Information Theory 10(2), 116–118 (1964), [DOI 10.1109/TIT.1964.1053661](https://doi.org/10.1109/TIT.1964.1053661). The original [three-page paper](https://luca-giuzzi.unibs.it/corsi/Support/papers-coding/@private/01053661.pdf) was retrieved; page 116, Theorem 1 and its coordinate-projection proof were checked.

The prior external unitary-perfect-number survey remains in [LITERATURE_AUDIT.md](../boolean-cut-cancellation-20261206/LITERATURE_AUDIT.md). This continuation does not claim to have re-read every linked historical proof or rerun all earlier computations.
