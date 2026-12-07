# Ordinary supply at 3 diverges in density in the local-parent construction

2026-12-07. This note is an addition to, and does not modify, `continuation_source_obstruction.md`. It proves a density statement about genuine prime parents and their complete ordinary closure. It gives no finite exceptional set, no uniform bound on `a`, and no solution of H2.

## 1. Definitions and the pointwise obstruction

Ordinary primes mean primes other than 2 and 5. For positive integers `a,e`, let `U(a,e)` be the canonical full ordinary closure of the two complete sources `2^a+1` and `5^e+1`: include every ordinary source factor, include every ordinary factor of `s+1` for each included prime `s`, and expand each distinct ordinary prime once. Repeated supply occurrences are counted in valuations even though their label is expanded only once. Every child is smaller than its parent, so this closure is finite.

Put

\[
T(a,e)=(2^a+1)(5^e+1)\prod_{s\in U(a,e)}(s+1),
\qquad B_3(a,e)=v_3(T(a,e)).
\]

In an exact H2 balance, the ordinary prime 3 has exponent one in the integer on the right, whenever it occurs. Thus for odd `a`, where 3 already occurs in the binary source, ordinary valuation equality requires `B_3=1`.

For a genuine prime `p`, define

\[
\nu_-(p)=\#\{q:q\text{ prime},\ q\mid p+1,\ q\equiv2\pmod3,
\ q\notin\{2,5\}\}.
\]

The primes counted here are distinct and at least 11.

### Lemma 1: a two-level lower bound for full ordinary supply

For every odd positive `a`, every positive `e`, and every ordinary prime `p|2^a+1`,

\[
B_3(a,e)
\ \ge\ v_3(2^a+1)+v_3(5^e+1)
       +\sum_{\substack{q\mid p+1\\q\equiv2\ (3)\\q\ne2,5}}v_3(q+1)
\ \ge\ 1+\nu_-(p).                                  \tag{1}
\]

**Proof.** The source includes `p`, hence full closure includes every counted ordinary child `q` of `p`. Every such `q` is expanded once and its row `q+1` contributes at least one factor 3. Distinct `q` give distinct factors in the row product. None is 3 itself. Their rows are separate from the two source factors, and all other factors have nonnegative valuations. The odd binary exponent already gives `3|2^a+1`. This proves (1), including cases where other collisions have occurred. ∎

If `3∤a`, then `v_3(2^a+1)=1` by the elementary lifting identity. In the prescribed-core construction, all prime factors of `a` exceed `B≥7`, so this sharper equality holds. It is not needed for the final inequality in (1).

The roles of 3 are deliberately distinguished: the fixed local forest `C` is 3-free, whereas the complete odd-`a` binary source forest contains the source root 3. If `e` is odd, the second source supplies another 3 and already violates uniqueness. If `e` is even, every counted `q` still supplies an additional 3. Choosing the five exponent or separating its descendants cannot remove this already present excess.

## 2. Conditional prime-density theorem

Let `K` be the splitting field of `x^3−2`. Fix an integer `M` divisible by 3 and a reduced residue `r mod M` with `r≡1 mod 3`. Write

\[
\mathcal B=\{p:p\text{ prime},\ p\equiv r\pmod M,
\ p\text{ splits completely in }K\}.
\]

The finitely many ramified primes may be omitted. This is the Chebotarev baseline used in the prescribed-core construction. Let `\mathcal E⊆\mathcal B` be any subset of positive lower relative density, in the precise sense

\[
\eta:=\liminf_{x\to\infty}
\frac{\#\{p\le x:p\in\mathcal E\}}
     {\#\{p\le x:p\in\mathcal B\}}>0.                \tag{2}
\]

For the complete squarefree-shift family in the earlier note, this relative density exists and is

\[
\prod_{q\nmid M}\left(1-\frac2{q(q-1)}\right)\ge\frac23.
\]

### Theorem 2: arbitrarily many distinct first-level suppliers of 3

For every fixed nonnegative integer `L`,

\[
\lim_{x\to\infty}
\frac{\#\{p\le x:p\in\mathcal E,\ \nu_-(p)\le L\}}
     {\#\{p\le x:p\in\mathcal E\}}=0.                \tag{3}
\]

Thus `ν_-(p)` tends to infinity in relative density along `\mathcal E`. This concerns counting by prime label `p`; it asserts no density statement about the corresponding exponent values `a`.

### Proof: finite independent residue variables

Fix a finite set `\mathcal Q` of primes `q≡2 mod 3`, excluding 2 and 5 and all primes dividing `M`. For a baseline prime `p`, consider the indicators

\[
I_q(p)=\mathbf1_{q\mid p+1},\qquad
N_{\mathcal Q}(p)=\sum_{q\in\mathcal Q}I_q(p).
\]

For this fixed finite set, the limiting distribution along `\mathcal B` is exactly the product of independent Bernoulli variables with

\[
\Pr(I_q=1)=\rho_q=\frac1{q-1}.                       \tag{4}
\]

Here is the justification, including the conditioning. Set `m=M∏_{q∈\mathcal Q}q`. The maximal abelian subextension of the `S_3` extension `K/Q` is `Q(ζ_3)`. Since `3|m`,

\[
K\cap\mathbb Q(\zeta_m)=\mathbb Q(\zeta_3),
\qquad [K\mathbb Q(\zeta_m):\mathbb Q]=3\varphi(m).
\]

Every reduced residue class modulo `m` extending `r mod M` is `1 mod 3`, so its cyclotomic automorphism is compatible with the identity on `K`. That pair is a singleton conjugacy class. The unconditional asymptotic Chebotarev theorem gives the same prime-counting coefficient `1/(3φ(m))` for every such reduced class. The Chinese remainder theorem therefore makes the residues modulo the finitely many `q` independent and uniform among their `q−1` nonzero classes. Exactly one class, namely `−1 mod q`, gives `I_q=1`. Exceptional primes `p=q` form only a finite set. This proves (4).

In particular the limiting mean and variance are

\[
\mu_{\mathcal Q}=\sum_{q\in\mathcal Q}\frac1{q-1},
\qquad
V_{\mathcal Q}=\sum_{q\in\mathcal Q}\rho_q(1-\rho_q)
\le\mu_{\mathcal Q}.                                \tag{5}
\]

No independence after the squarefree restriction defining `\mathcal E` is assumed.

### Proof: divergent mean and transfer to the squarefree subset

Take `\mathcal Q_z` to contain all eligible primes at most a fixed cutoff `z`. The prime number theorem in the fixed progression `2 mod 3` says

\[
\pi(z;3,2)\sim\tfrac12\operatorname{Li}(z).
\]

Partial summation gives

\[
\sum_{\substack{q\le z\\q\equiv2\ (3)}}\frac1q
\sim\tfrac12\log\log z.
\]

Replacing `1/q` by `1/(q−1)` changes the sum by a bounded amount, and omitting the finitely many divisors of `10M` does not affect divergence. Consequently `μ_{\mathcal Q_z}→∞`.

For fixed `z` with `μ_{\mathcal Q_z}>L`, Chebyshev's inequality applied to the finite limiting distribution gives

\[
\limsup_{x\to\infty}
\frac{\#\{p\le x:p\in\mathcal B,\ N_{\mathcal Q_z}(p)\le L\}}
     {\#\{p\le x:p\in\mathcal B\}}
\le\frac{\mu_{\mathcal Q_z}}
          {(\mu_{\mathcal Q_z}-L)^2}.                 \tag{6}
\]

Since `ν_-(p)≥N_{\mathcal Q_z}(p)` and `\mathcal E⊆\mathcal B`, (2) implies

\[
\limsup_{x\to\infty}
\frac{\#\{p\le x:p\in\mathcal E,\ \nu_-(p)\le L\}}
     {\#\{p\le x:p\in\mathcal E\}}
\le\frac1\eta\,
\frac{\mu_{\mathcal Q_z}}
     {(\mu_{\mathcal Q_z}-L)^2}.                     \tag{7}
\]

For the specific squarefree-shift family one may replace `1/η` by `3/2`. Finally let the fixed cutoff `z` tend to infinity. The right side tends to zero, proving (3). The order of limits is essential: `x→∞` first at each fixed `z`, then `z→∞`. No estimate uniform in a growing Chebotarev modulus is used. ∎

## 3. Consequences for full source completion

### Corollary 3: uniformity over every choice of the five exponent

Let `\mathcal E` be the positive-density prescribed-core family, and for each `p∈\mathcal E` choose the admissible odd exponent `a(p)` from that construction. For every fixed positive integer `K_0`,

\[
\lim_{x\to\infty}
\frac{\#\{p\le x:p\in\mathcal E,
\ \exists e\ge1:\ B_3(a(p),e)\le K_0\}}
     {\#\{p\le x:p\in\mathcal E\}}=0.                \tag{8}
\]

Indeed the set in the numerator is contained in `ν_-(p)≤K_0−1` by Lemma 1, independently of `e`. Theorem 2 applies. In particular the prime parents whose full source completion could have unique ordinary supply have relative density zero in the constructed family. The same conclusion holds if `e` is restricted to every literal H2 filter; restricting the existential set only makes it smaller.

The construction is stronger than a finite empirical failure rate: for each fixed capacity at 3, the fraction staying below that capacity tends to zero. Each cause of excess is an explicit second-level row `q+1`, with different genuine prime labels `q`. Additional source or descendant factors have nonnegative valuations and cannot repair the excess.

### Corollary 4: complete noncolliding one-root closures are sparse even without an odd source

If the complete ordinary closure of a root prime `p` has unique ordinary supply, then `ν_-(p)≤1`: two distinct counted children would already give two different suppliers of the ordinary prime 3. If that closure is 3-free, then `ν_-(p)=0`.

Consequently both classes have relative density zero in every positive-density baseline subfamily `\mathcal E` above. This conclusion needs no assumption about bounded transfer, leaf count, tree depth, or source exponents.

## 4. The exact remaining limitation

Density zero is compatible with an infinite exceptional set. Equation (3) is a statement for every **fixed** `L`; it gives neither an eventual pointwise lower bound tending to infinity nor a finite list of permissible prime parents. It also does not show that the surviving zero-density set is empty.

In particular, the source-order condition needed in a proposed square-scale overlap argument itself selects a zero-density family of primes. The preceding density exclusion does not control its intersection with the exceptional complete-closure family. Neither the complete ordinary source product nor both hub budgets follow from a density estimate. H2 and the general fixed-`e` escape issue remain unresolved.

## 5. Inputs and duplicate check

The only external distribution input is the unconditional asymptotic Chebotarev density theorem. The prime number theorem for the fixed progression `2 mod 3` used above is its cyclotomic special case, and reciprocal-prime divergence follows by the displayed partial-summation argument. A verified primary research source that explicitly states the unconditional asymptotic is Ethan Simpson Lee, *The prime number theorem for primes in arithmetic progressions at large values*, **Quarterly Journal of Mathematics** 74 (2023), 1505–1533, Appendix A, equation (A1): [published article](https://academic.oup.com/qjmath/article/74/4/1505/7240642?searchresult=1), [DOI](https://doi.org/10.1093/qmath/haad031). Conditional explicit variants discussed elsewhere in that article are not invoked.

The positive relative density of the squarefree-shift subset is the earlier proved Chebotarev/Brun–Titchmarsh argument in `continuation_source_obstruction.md`, extending `Reports/local-root-witness-obstruction-20261207/PROOF.md`. It is used only through (2).

Targeted duplicate checks found related finite-modulus prime-density arguments in `Reports/small-prime-capacities-20261204/MESH_CAPACITIES.md`, and exponent-density statements in `Reports/joint-budgets-20261204/WEIGHT_CONE.md`. Neither is counted as newly invented machinery. This note's application is the two-level multiplicity lower bound (1) combined with finite-dimensional conditional distributions to show that full ordinary supply at 3 diverges in density throughout the previously constructed positive-density parent family. The odd-source direct-root congruences in `Reports/direct-root-charge-20261207/PROOF.md` and reserved-source exclusions in `Reports/small-prime-capacities-20261204/RESERVED_PATHS.md` were also checked; they do not give this conditional prime-parent density conclusion. This is a scoped repository comparison, not a claim of mathematical literature-wide novelty.

No finite experiment, probabilistic primality test, or extrapolated search cutoff is used in this note's proofs. The probabilistic terminology refers to exact limiting proportions obtained from finite CRT classes.
