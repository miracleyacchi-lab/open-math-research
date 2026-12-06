# Independent review: weighted separation of Boolean cancellation factors

Date: 2026-12-06 JST. Reviewer: `/root/literature_audit`.

This is an independent mathematical review for the continuation after main `7440a70`. It does not modify the repository. All claims below concern the restricted exact source-forest setting already defined in the project; they do not prove the original H2 or general Erdős #1052.

## 1. Definitions and inherited facts

Fix one actual source forest. Use the established notation

\[
Q=\beta^n+1,\quad d=n-H(S),\quad
k=c_{\rm src}+W(S),\quad t=\gamma^k-\beta^d,
\qquad 1\le t<\beta^d\le\beta^n<Q.
\]

For a base ancestor ideal A, choose any r distinct available frontier labels p_1,...,p_r. They need not constitute the full frontier. For B contained in [r], let g_B be the cancellation factor at A union {p_i:i in B}. The established facts used are

\[
g_B\mid t,\qquad
F_B=\prod_{i\in B}\frac{p_i+1}{p_i},\qquad
1\le F_B<2,
\]

and, if F_B/F_C=a/b is reduced,

\[
\gcd(g_B,g_C)\mid |a-b|\quad(B\ne C).
\tag{1}
\]

No ordinary prime is inverted to obtain (1). Indeed the root-replacement identities have the integral form

\[
M_B\Delta_B=V-R_AF_B.
\]

Then b M_B Delta_B - a M_C Delta_C = (b-a)V. A common divisor of g_B and g_C divides this integer and is coprime to V, because it divides t and V is supported on 2 and 5. This proof also covers a cancellation prime equal to a changed frontier label.

Write

\[
P_J=\prod_{i\in J}p_i,\qquad
P=P_{[r]}\le R_A\le R_0\le Q,\qquad
\Omega=\log P.
\]

For r>=1, Omega>0. All coordinates have positive weights log p_i. The case r=0 consists of one cut and is handled separately.

## 2. The arithmetic reduction: strict multiplicative separation

For distinct B,C, set U=B\\C and Z=C\\B. Common coordinates cancel. Before reducing F_U/F_Z, its positive numerator and denominator are

\[
X=\prod_{i\in U}(p_i+1)\prod_{i\in Z}p_i,
\qquad
Y=\prod_{i\in U}p_i\prod_{i\in Z}(p_i+1).
\]

They satisfy

\[
|X-Y|=P_{B\mathbin\triangle C}|F_U-F_Z|
<P_{B\mathbin\triangle C}.
\]

The difference is nonzero. If F_U=F_Z, the largest prime in U union Z would divide the denominator on one side but could divide no numerator q+1 on the other side: every such q is a strictly smaller odd prime, so q+1 is smaller than that largest prime. Hence the reduced difference obeys

\[
\boxed{1\le\Delta(B,C):=|a-b|
\le|X-Y|<P_{B\mathbin\triangle C}.}
\tag{2}
\]

Consequently, for every integer m>=2,

\[
m\mid g_B,\ m\mid g_C,\ B\ne C
\quad\Longrightarrow\quad
\boxed{m<P_{B\mathbin\triangle C}.}
\tag{3}
\]

This holds for composite m as well as prime powers. Its proof does not use a residue-class classification.

There is also a version which needs no common modulus:

\[
g_Bg_C=\operatorname{lcm}(g_B,g_C)\gcd(g_B,g_C)
\le t\gcd(g_B,g_C)
\le t\Delta(B,C)
<tP_{B\mathbin\triangle C}.
\tag{4}
\]

This is valid for all distinct B,C, including cancellation factors with different prime divisors.

## 3. A stronger source-ratio version

The entire source product is exactly

\[
F_S:=\prod_{p\in S}\frac{p+1}{p}
=\frac{\beta^{H(S)}\gamma^k}{Q}
=\frac{\beta^n+\beta^{H(S)}t}{Q}
<\frac{\gamma^k}{\beta^d}
=1+\frac{t}{\beta^d}.
\tag{5}
\]

For x,y>=1, |x-y|<=xy-1. Therefore

\[
|F_U-F_Z|\le F_{U\cup Z}-1\le F_S-1
<\frac{t}{\beta^d}.
\]

Thus (2) and (4) can be strengthened to

\[
\boxed{\Delta(B,C)<\frac{t}{\beta^d}P_{B\mathbin\triangle C},}
\qquad
\boxed{g_Bg_C<\frac{t^2}{\beta^d}P_{B\mathbin\triangle C}.}
\tag{6}
\]

Put lambda=beta^d/t>1. For a shared modulus m, the effective multiplicative separation threshold may be taken as lambda m. For a large-factor threshold T, it may be taken as lambda T^2/t. The weaker thresholds m and T^2/t already imply all Q-based corollaries below; retaining lambda gives a strict improvement on each particular source.

The strict inequality in (5) is essential and correct: Q=beta^n+1 is strictly larger than beta^n. One must not write F_S=gamma^k/beta^d; the source factor 1+beta^(-n) would then be lost.

For reference, the exact source gap is

\[
\boxed{\alpha_S=F_S-1
=\frac{\beta^{H(S)}t-1}{Q}.}
\tag{5a}
\]

If r>=1, then S is nonempty, so 0<alpha_S<t/beta^d<1. The exact bound is Delta(B,C)<=alpha_S P_(B triangle C), with a non-strict inequality. Replacing alpha_S by the strictly larger t/beta^d gives the strict inequality (6). A separation claim with threshold m/alpha_S or T^2/(t alpha_S) must preserve this distinction; the already stated strict thresholds use beta^d/t and are safe.

## 4. A general weighted binary-family lemma

Let C be any family of subsets of [r] satisfying

\[
P_{B\mathbin\triangle C}>\mu>1
\quad\text{for all distinct }B,C\text{ in the family}.
\tag{7}
\]

Equivalently, C has strict minimum weighted Hamming distance greater than log mu for coordinate weights log p_i. The following are elementary weighted forms of standard coding arguments. Their proofs are included so that no unverified external theorem is needed.

### 4.1 Coordinate projection

If J is any coordinate set with P_J<=mu, then projection of C onto [r]\\J is injective. Two words agreeing there would differ only inside J, contrary to (7). Consequently

\[
\boxed{|C|\le2^{r-|J|}.}
\tag{8}
\]

Order the labels increasingly and let k_mu be the largest prefix length whose product is at most mu. Then |C|<=2^(r-k_mu). This is the strongest bound of the form (8), since the k smallest positive weights minimize the weight of a k-element set.

For 0<=k<=r, the k smallest weights have sum at most k Omega/r. Thus

\[
k_\mu\ge\min\left(r,\left\lfloor\frac{r\log\mu}{\Omega}\right\rfloor\right).
\tag{9}
\]

In particular, if 0<delta<=1 and mu>=Q^delta, then k_mu>=floor(delta r), giving density at most 2^(-floor(delta r)). If mu>=P, the whole coordinate set is allowable and |C|<=1.

### 4.2 Weighted balls

Define

\[
\mathcal B_\mu=\{J\subseteq[r]:P_J\le\sqrt\mu\},
\qquad b_\mu=|\mathcal B_\mu|.
\]

The translated families B triangle B_mu, for B in C, are pairwise disjoint. An intersection would give B triangle C=J triangle J' with J,J' in B_mu, whence

\[
P_{B\mathbin\triangle C}=P_{J\mathbin\triangle J'}
\le P_JP_{J'}\le\mu,
\]

contrary to (7). Therefore

\[
\boxed{|C|\le\left\lfloor\frac{2^r}{b_\mu}\right\rfloor.}
\tag{10}
\]

The bound does not require equal or comparable root weights.

A useful fully explicit lower bound on b_mu follows from a uniformly chosen k-element subset J. Its expected weight is k Omega/r. Markov's inequality at threshold log(mu)/2 gives, for every integer 0<=k<r log(mu)/(2 Omega),

\[
\boxed{b_\mu\ge
\left(1-\frac{2k\Omega}{r\log\mu}\right)\binom rk.}
\tag{11}
\]

Since the cardinality layers are disjoint, the stronger sum of these lower bounds is also valid:

\[
b_\mu\ge\sum_{k=0}^r
\max\left(0,1-\frac{2k\Omega}{r\log\mu}\right)\binom rk.
\tag{12}
\]

If mu>=Q^delta, replace the factor by max(0,1-2k/(delta r)) to obtain a lower bound independent of the individual root sizes. For any fixed epsilon with 0<epsilon<delta/2, choosing k=floor((delta/2-epsilon)r) gives the density estimate

\[
\frac{|C|}{2^r}\le
\frac{\delta}{2\varepsilon\binom r{\lfloor(\delta/2-\varepsilon)r\rfloor}}.
\tag{13}
\]

No assertion that b_mu always dominates an ordinary Hamming ball of radius floor(r log(mu)/(2 Omega)) is made. That assertion is false for general unequal weights; (11)-(12) are the valid averaging replacements.

### 4.3 Exact integer Plotkin inequality

Put s=|C| and suppose s>=2. Let a_i be the number of words of C containing i. Each coordinate differs on a_i(s-a_i) unordered pairs. Multiplying (7) over all pairs gives

\[
\boxed{
\mu^{\binom s2}
<\prod_{i=1}^r p_i^{a_i(s-a_i)}
\le P^{\lfloor s^2/4\rfloor}.
}
\tag{14}
\]

In particular, when 2 log(mu)>Omega,

\[
s<\frac{2\log\mu}{2\log\mu-\Omega}.
\tag{15}
\]

This last inequality is weaker than keeping the integer floor in (14). In fact, for every integer j>=2,

\[
\boxed{\mu\ge Q^{j/(2j-1)}\quad\Longrightarrow\quad s\le2j-2.}
\tag{16}
\]

For proof, a subfamily of size 2j-1 would have binomial(2j-1,2)=(2j-1)(j-1) and floor((2j-1)^2/4)=j(j-1). Substitution into (14) contradicts mu>=Q^(j/(2j-1)) and P<=Q. This also explains the exact threshold plateau: floor(s^2/4)/binomial(s,2) equals j/(2j-1) at both s=2j-1 and s=2j.

Thus mu>=Q^(2/3) gives at most 2 words, and mu>=Q^(3/5) gives at most 4. The weaker real-valued estimate (15) alone misses the former improvement.

## 5. Applying the lemma to shared cancellation levels

For m>=2, let C_m={B:m divides g_B}. Take mu=m in Section 4, or the stronger mu=lambda m from Section 3. Every conclusion is valid for composite m. If m does not divide t, C_m is empty.

Because adjacent g_B are coprime, C_m is also independent in the Boolean cube. For r>=1, pairing along one coordinate gives |C_m|<=2^(r-1). Thus for m>=Q^delta with 0<delta<=1,

\[
\boxed{\frac{|C_m|}{2^r}
\le\min\left(\frac12,2^{-\lfloor\delta r\rfloor}\right).}
\tag{17}
\]

At delta>=1 the actual family is empty, since g_B<=t<Q. Formula (17) remains a safe weaker statement.

The weighted-ball and exact Plotkin bounds can be used simultaneously with (17), taking their minimum. These conclusions do not require m to divide the older c_Q collision modulus and do not require the density to exceed 3/8.

## 6. Applying the lemma to large cancellation factors themselves

For a real threshold T>0, set G_T={B:g_B>=T}. If T^2>t, equation (4) gives (7) with

\[
\mu=\frac{T^2}{t}>1.
\]

Independently of the condition T^2>t, the stronger source version (6) gives the strict separation threshold

\[
\mu_* = \frac{\beta^d T^2}{t^2}.
\]

All projection, ball, and Plotkin inequalities of Section 4 apply whenever mu_*>1, equivalently T^2>t^2/beta^d. This can hold when T^2<=t. In this broader range, the factor 1/2 from adjacency must not be appended without a separate argument. The elementary adjacency proof uses g_B g_C<=t for adjacent cuts and therefore requires T^2>t to exclude two such cuts from G_T. No fixed prime or fixed common prime-power divisor is required for either version.

The distinction is realized in an actual known solution. For 87360=2^6*3*5*7*13, the beta=2 source has roots and rows 13+1=2*7, 7+1=8, with d=2, k=1, t=1. The one-coordinate frontier {13} has cancellation factors 1 at both immediate cuts. At T=1, mu_*=4>1, but G_T has density 1, not at most 1/2. Weighted separation remains correct because the sole nonzero weighted difference has root product 13>4. Thus mu_*>1 alone genuinely does not imply adjacency independence.

For completeness, multiplying the actual factor inequality (4), without first replacing the individual g_B by T, gives for every family C of s>=2 cuts

\[
\boxed{
\left(\prod_{B\in C}g_B\right)^{s-1}
<t^{\binom s2}P^{\lfloor s^2/4\rfloor}.
}
\tag{18}
\]

Using (6) strengthens t in the right-hand side to t^2/beta^d.

Suppose 1/2<theta<1 and T>=Q^theta. Because t<Q,

\[
\mu=\frac{T^2}{t}>Q^{2\theta-1}.
\]

Write delta=2theta-1. Here the independent extra hypothesis T^2>t is automatic from T>=Q^theta, theta>1/2, and t<Q. The adjacency bound therefore also applies: two adjacent factors have product at most t, so they cannot both be at least T. We obtain

\[
\boxed{\frac{|G_T|}{2^r}
\le\min\left(\frac12,2^{-\lfloor(2\theta-1)r\rfloor}\right).}
\tag{19}
\]

For theta>3/4, (15) gives a bound on the absolute number of cuts, independent of r:

\[
|G_T|<\frac{2(2\theta-1)}{4\theta-3}.
\tag{20}
\]

The exact integer form is stronger. For every integer j>=2,

\[
\boxed{
T\ge Q^{(3j-1)/(4j-2)}
\quad\Longrightarrow\quad |G_T|\le2j-2.
}
\tag{21}
\]

In particular,

\[
T\ge Q^{5/6}\Longrightarrow |G_T|\le2,
\qquad
T\ge Q^{4/5}\Longrightarrow |G_T|\le4.
\]

If theta>=1, the family is empty because every g_B<=t<Q. Thresholds are real throughout; no unjustified integer divisibility by T^2/t is used.

## 7. Scope and the remaining obstacle

The new arithmetic step is (2), and its threshold extension (4), obtained from actual source subset ratios and the two-cut gcd lemma. Coordinate projection, disjoint balls, and pair-distance summation are standard coding arguments applied to this step. The stronger factor in (6) uses the exact source ratio.

The results control every Boolean frontier dimension and arbitrarily low support densities. They also count large g_B directly, so the cancellation need not share a common prime-power level. They do not show that a large hypothetical solution must contain a sufficiently large collection of such factors, or that the relevant complementary residual heights must be small.

The minimum-distance condition by itself cannot be expected to give a uniform bound on support size for every fixed relative threshold below one half. In an abstract cube with equal positive weights, a greedy construction chooses exponentially many words at pair distance greater than delta r when delta<1/2: a maximal such family covers the cube by balls of radius floor(delta r), giving size at least 2^r/sum_(j<=floor(delta r)) binomial(r,j). This is an obstacle to using only the code-distance property; it is not a construction of actual source forests or unitary perfect numbers.

Neither this review nor the preceding marked-root analysis supplies a uniform bound on a,e or all source leaves. In particular no general-H2 or Erdős #1052 solution is inferred.

## 8. Primary bibliographic checks for the standard coding methods

The arguments above are proved in full. These references identify the classical methods and are not a claim that the weighted arithmetic application already appears in the original papers.

- R. W. Hamming, "Error Detecting and Error Correcting Codes," Bell System Technical Journal 29(2), 147-160 (April 1950), DOI [10.1002/j.1538-7305.1950.tb00463.x](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x). The [publisher page](https://onlinelibrary.wiley.com/doi/10.1002/j.1538-7305.1950.tb00463.x) was opened and confirms authorship, title, date, volume, and pages. Full original article text was not acquired in this review.
- M. Plotkin, "Binary Codes with Specified Minimum Distance," IRE Transactions on Information Theory 6(4), 445-450 (September 1960), DOI [10.1109/TIT.1960.1057584](https://doi.org/10.1109/TIT.1960.1057584). The [IEEE primary metadata](https://ieeexplore.ieee.org/abstract/document/1057584?section=abstract) were confirmed by indexed publisher search. Direct publisher opening did not yield the full paper. The original journal name is IRE Transactions, not the later IEEE title.
- R. C. Singleton, "Maximum Distance q-Nary Codes," IEEE Transactions on Information Theory 10(2), 116-118 (April 1964), DOI [10.1109/TIT.1964.1053661](https://doi.org/10.1109/TIT.1964.1053661). A [three-page scan of the original paper](https://luca-giuzzi.unibs.it/corsi/Support/papers-coding/@private/01053661.pdf) was opened. Its page 116, Theorem 1 and its proof explicitly use coordinate projection and the number of possible symbol assignments.

Web citation handles available to the parent after opening/searching them in the root context: `turn411532726search0` or `turn449149707search0` (IEEE Plotkin metadata); `turn403000801view1` (Hamming publisher page); `turn449149707view0` (Singleton original scan). No inverse Littlewood-Offord theorem is invoked.

## 9. Additional main result: cancellation mean from small coordinate fibers

This section verifies the parent's subsequent product argument. It uses the full common-divisor information, rather than only the large-threshold distance condition, and controls all positive threshold exponents. In particular, cancellation assembled from many small prime factors is included.

### 9.1 The elementary divisor-product lemma

If a_1,...,a_L are positive divisors of a positive integer t, then

\[
\boxed{\prod_{i=1}^L a_i\ \mid\
t\prod_{1\le i<j\le L}\gcd(a_i,a_j).}
\tag{22}
\]

For proof, fix a prime ell and a level h=1,...,v_ell(t). Let n_h be the number of i such that ell^h divides a_i. For every integer n_h>=0,

\[
n_h\le1+\binom{n_h}{2}.
\]

Summing over levels gives

\[
\sum_i v_\ell(a_i)
\le v_\ell(t)+\sum_{i<j}\min(v_\ell(a_i),v_\ell(a_j)),
\]

which proves the divisibility. Levels with n_h=0 cause no problem; they contribute 0 to the left and 1 to the scalar t budget. If t=1, all a_i=1 and the statement is immediate.

### 9.2 Applying the lemma to a k-coordinate fiber

Choose J contained in [r] of size k, 1<=k<=r, and put L=2^k. For each fixed outside-coordinate choice X contained in [r]\\J, the fiber consists of the L cuts X union U, U contained in J. The reduced ratio differences inside it are independent of X, since

\[
\frac{F_{X\cup U}}{F_{X\cup Z}}=\frac{F_U}{F_Z}.
\]

Define the positive integer

\[
D_J=\prod_{\{U,Z\}\subseteq 2^J,\ U\ne Z}\Delta(U,Z),
\tag{23}
\]

where each unordered pair occurs exactly once. Equations (1) and (22) give for every fiber

\[
\boxed{\prod_{U\subseteq J}g_{X\cup U}\mid tD_J.}
\tag{24}
\]

For adjacent U,Z, the reduced ratio is (p+1)/p or its reciprocal, so Delta(U,Z)=1 exactly. Among all unordered pairs of L binary words, a fixed coordinate differs on L^2/4 pairs. Exactly L/2 of these pairs are adjacent in that coordinate. Therefore that coordinate occurs in

\[
\frac{L^2}{4}-\frac L2=\frac{L(L-2)}4
\]

nonadjacent pairs. Consequently, for k>=2, (2) gives the strict bound

\[
\boxed{D_J<P_J^{L(L-2)/4}.}
\tag{25}
\]

Strictness is justified because there is at least one nonadjacent pair when k>=2, and every such reduced difference is strictly less than its symmetric-difference root product. For k=1 there are no nonadjacent pairs, D_J=1, and (25) must be replaced by equality with exponent 0. This is the only boundary distinction needed here.

There are exactly 2^r/L disjoint fibers. Multiplying (24) over them and taking the 2^r-th root gives

\[
\boxed{
\left(\prod_{B\subseteq[r]}g_B\right)^{1/2^r}
\le(tD_J)^{1/L}
\le t^{1/L}P_J^{(L-2)/4}.
}
\tag{26}
\]

The final inequality is strict for k>=2. For k=1 it is the usual adjacent-pair bound, with right-hand side sqrt(t).

The exact source gap can optionally be kept. There are L(L-1-k)/2 nonadjacent unordered pairs. The non-strict bound Delta(U,Z)<=alpha_S P_(U triangle Z) therefore yields, for every k>=1,

\[
\boxed{
\left(\prod_Bg_B\right)^{1/2^r}
\le t^{1/L}\alpha_S^{(L-1-k)/2}P_J^{(L-2)/4}.
}
\tag{27}
\]

At k=1 the exponent of alpha_S is 0. Since r>=1, alpha_S>0, so no zero-power ambiguity is present. The weaker bound (26), which discards alpha_S<1, suffices for the uniform corollary.

### 9.3 Smallest roots and an explicit vanishing exponent

Choose J to be the k smallest of the r selected frontier labels. The logarithmic averaging argument gives P_J<=P^(k/r), so (26) implies

\[
\boxed{
\left(\prod_Bg_B\right)^{1/2^r}
\le t^{2^{-k}}P^{k(2^k-2)/(4r)}
\le Q^{2^{-k}+k(2^k-2)/(4r)}
\quad(1\le k\le r).
}
\tag{28}
\]

Taking the minimum over k gives

\[
\boxed{
\left(\prod_Bg_B\right)^{1/2^r}\le Q^{\varepsilon_r},
\qquad
\varepsilon_r=\min_{1\le k\le r}
\left(2^{-k}+\frac{k(2^k-2)}{4r}\right).
}
\tag{28a}
\]

The last inequality uses t<Q and P<=Q. It is safe to state it non-strictly. Since the choice k=1 gives 1/2, epsilon_r<=1/2 for every r>=1.

The parent's stated explicit estimate is correct. For r>=16, write x=(1/2)log_2(r/log_2(r))>=1 and choose k=floor(x). Then

\[
2^{-k}<2\sqrt{\frac{\log_2r}{r}},\qquad
\frac{k(2^k-2)}{4r}\le\frac18\sqrt{\frac{\log_2r}{r}},
\]

hence epsilon_r<(17/8)sqrt(log_2(r)/r).

An equally short optional improvement is obtained by choosing k=floor(x)+1. For r>=16,

\[
k\le x+1\le\tfrac12\log_2r,\qquad
2^k\le2\sqrt{\frac r{\log_2r}},\qquad
2^{-k}<\sqrt{\frac{\log_2r}{r}}.
\]

The middle inequality k<=log_2(r)/2 follows from log_2(log_2(r))>=2. These bounds give

\[
\boxed{\varepsilon_r<\frac54\sqrt{\frac{\log_2r}{r}}
\quad(r\ge16).}
\tag{29}
\]

Either explicit constant proves epsilon_r=O(sqrt(log(r)/r)) and epsilon_r tends to 0.

### 9.4 Every positive threshold exponent

Every log g_B is nonnegative. Applying Markov's inequality to the arithmetic mean of these logarithms, which is bounded by (28), gives for every theta>0

\[
\boxed{
\frac{|\{B\subseteq[r]:g_B\ge Q^\theta\}|}{2^r}
\le\min\left(1,\frac{\varepsilon_r}{\theta}\right).
}
\tag{30}
\]

For each fixed theta>0, the right-hand side tends to 0 as r tends to infinity. No assumption theta>1/2, no large prime-power factor, and no single common modulus is needed. Section 9.6 below further improves this conclusion to exponential density decay for every fixed theta>0. For theta>3/4 the earlier pair-distance argument also gives an absolute count independent of r; that remains a compatible complementary estimate.

### 9.5 Comparison with the preceding Boolean collision-modulus theorem

The earlier arbitrary-radius theorem used an lcm D_s of selected reduced differences and therefore used the maximum of their prime valuations. The new fiber lemma uses a product of all pair differences and the sum of the pair valuations, with the elementary level inequality n<=1+binomial(n,2). Thus (24) is not merely the previous lcm divisibility formula with renamed symbols. The two divisibility bounds need not dominate each other for every fixed collection of arithmetic data.

The new quantitative conclusion comes from bounding D_J by the actual root mass of a small coordinate set, then using identical bounds on every disjoint fiber and choosing k as a slowly increasing function of r. It is based on the same arbitrary two-cut gcd identity and an elementary gcd-product bound, not a newly invented general coding principle.

This result still does not force the frontier width r to grow with the source exponents. Sources with bounded or slowly growing frontier widths, or configurations in which no sufficiently large cancellation is forced, remain outside a completed finiteness argument. Formula (30) therefore does not by itself close H2 or Erdős #1052.

### 9.6 Final corollary: exponential density decay at every positive threshold

This is a further use of the same divisor-product lemma (22), and is the final addition reviewed for the public proof. No new external result is required.

Fix 0<theta<1. Choose an integer s>=2 and a coordinate number 0<=k<=r such that

\[
s\theta\ge1+\frac{k}{r}\left\lfloor\frac{s^2}{4}\right\rfloor.
\tag{31}
\]

Let J be the k smallest selected root coordinates, with P_empty=1 when k=0. Suppose a fixed J-fiber contains s distinct cuts B_1,...,B_s with all g_(B_a)>=Q^theta. The divisor-product lemma and the pairwise collision bound give

\[
\prod_{a=1}^s g_{B_a}
\le t\prod_{a<b}\gcd(g_{B_a},g_{B_b})
\le t\prod_{a<b}D(B_a,B_b)
<t\prod_{a<b}P_{B_a\mathbin\triangle B_b}.
\]

All differences are supported on J. If a_i is the number of these cuts containing coordinate i, then

\[
\prod_{a<b}P_{B_a\mathbin\triangle B_b}
=\prod_{i\in J}p_i^{a_i(s-a_i)}
\le P_J^{\lfloor s^2/4\rfloor}
\le Q^{(k/r)\lfloor s^2/4\rfloor}.
\]

Together with t<Q, the high-factor condition would imply

\[
Q^{s\theta}\le\prod_{a=1}^s g_{B_a}
< Q^{1+(k/r)\lfloor s^2/4\rfloor},
\]

contradicting (31). In particular equality in (31) is sufficient to exclude s such cuts. Each fiber contains at most s-1 of them, so

\[
\boxed{
\frac{|\{B:g_B\ge Q^\theta\}|}{2^r}
\le\min\left(1,(s-1)2^{-k}\right).
}
\tag{32}
\]

If 2^k<s, including k=0, the assertion that each fiber has at most s-1 such cuts is already true from its cardinality. No nonexistent s-tuple is used in that case.

A uniformly admissible choice for every 0<theta<1 is

\[
\boxed{
s=\left\lceil\frac2\theta\right\rceil,\quad
f=\left\lfloor\frac{s^2}4\right\rfloor,\quad
k=\left\lfloor\frac{r(s\theta-1)}f\right\rfloor.
}
\tag{33}
\]

Here s>=3, s theta>=2, and f>=s-1>s theta-1. Thus 0<=k<=r-1, in particular k is an allowed coordinate number; the floor guarantees (31). For each fixed theta, the coefficient (s theta-1)/f is strictly positive and independent of r, so (32) is exponential density decay as r tends to infinity. If theta>=1 the family is empty because g_B<=t<Q, completing the all-positive-theta statement.

The requested examples are exact:

\[
\theta=\tfrac14:\quad s=8,\ f=16,\ k=\lfloor r/16\rfloor,
\qquad\rho\le\min(1,7\cdot2^{-\lfloor r/16\rfloor});
\]

\[
\theta=\tfrac12:\quad s=4,\ f=4,\ k=\lfloor r/4\rfloor,
\qquad\rho\le\min(1,3\cdot2^{-\lfloor r/4\rfloor}).
\]

This proof controls the full cancellation factors, including products of many individually small prime powers. It does not assume that the high factors share one fixed divisor. As with the preceding theorems, it gives a bound inside each chosen one-step Boolean family, not a count over all ancestor ideals and not a finiteness proof for the source exponents.

## Review decision

The proposed weighted separation, projection, weighted-ball, exact integer Plotkin, large-g threshold, subsequent small-fiber geometric-mean, and final all-positive-threshold exponential-density theorems are mathematically valid with the definitions and boundary cases above. The stronger source factor (6), exact alpha line (5a), and non-strict alpha refinement (27) are also valid. The essential restrictions to retain are: strict pair inequalities require distinct cuts; product-over-pairs statements require s>=2; r=0 must be treated separately when dividing by Omega; using mu_*>1 for the strengthened large-g packing does not itself authorize the separate adjacency bound, whose stated sufficient condition is T^2>t; the D_J root-product inequality is an equality at k=1 and strict only for k>=2; k=0 and fibers of size below s in (32) are handled by the trivial cardinality bound; and a density/large-factor upper bound is not by itself an exponent-finiteness proof.
