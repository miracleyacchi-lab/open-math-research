# Erdős 1052 — unconditional terminal-denominator reduction of the dyadic exponent

2026-12-09 (JST). **M** = elementary paper proof; **C** = finite independent arithmetic controls; **O** = original H2 and general #1052 open; **P** = no new Lean compilation or official acceptance. This is a conditional equivalence, not a uniform bound on the terminal denominator.

## 1. Literal assignment and earlier inputs

The assigned proposition is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`: an **absolute** upper bound on `a=padicValNat 2 n`, with all original 5-adic restrictions, `e >= 41`, both even and odd `e`, and all binary congruence restrictions preserved (exact statement: `Erdos1052/Reports/h2-further-proof-20261207/TARGET_H2.txt`). We work with the broader exact balance

\[
 (2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p,\tag{E}
\]

where `a,e>=1`, `P` finite, its primes are distinct and exclude 2 and 5. Unique ordinary-prime supply follows from the valuation-one right side. Hence the ordinary primes form intrinsic, disjoint, decreasing, complete plus-closed trees, supplied by the two true sources. For every ordinary vertex `p` its row has `p+1=2^h 5^w prod(children)` with `h>=1`; each child is a distinct ordinary prime. A terminal virtual `1` is not a prime.

The exact whole-path recurrence and monotone denominator are **inherited** from `Erdos1052/Reports/global-denominator-finite-windows-20261209/PROOF.md`. The unrestricted prime-ray irrationality and the finite T-saturation/unique-incoming predecessor argument are **inherited** respectively from `Erdos1052/Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md` and `Erdos1052/Reports/two-path-witness-20261205/PROOF.md`. The new application is to the reversed **bounded terminal-shadow** of a complete genuine prime path, eliminating *all* assumptions on the five charge. For independently reproducible assurance we reprove the finite-state argument below with a self-contained, deliberately loose numerical bound. The main lemma is stronger than the preceding report's version that assumes `W(gamma)<=K`.

The earlier `fermat-five-adic-forks-20261209` report had removed the five-charge bound only when the root is not 1 modulo 5; this report removes that residue hypothesis as well. `odd-truncation-concentration-20261209` studies full forest cutoff denominators, a distinct statistic.

## 2. Complete-path rational shadows

Let `p_0=r,...,p_(ell-1),p_ell=1` be any complete root-to-leaf path, and let `m_i=(p_i+1)/p_(i+1)` (even integer >=2). Put

\[
 x_0=1,\quad x_{i+1}=\frac{x_i+1}{m_i},\quad
 T_i=\prod_{0\le j<i}m_j,\quad D_\gamma=\operatorname{den}(x_\ell).
\]

As before,
\[
0<x_i\le1,\quad p_i-x_i=\frac{r-1}{T_i},\quad
\operatorname{den}(x_i)=\frac{T_i}{\gcd(r-1,T_i)}\mid D_\gamma.
\tag{1}
\]

If `D_gamma<=N`, then at every row `x_i>=1/N`, whence `m_i=(x_i+1)/x_(i+1)<=2N`; in particular its last-row multiplier is `p_(ell-1)+1<=2N`, so the real leaf prime `p_(ell-1)<=2N-1`.

Reverse the path from this leaf, **excluding** the final virtual transition. Let `q_0=p_(ell-1)`, and `q_1,...,q_t=r` be the primes upwards. Let `y_0=x_(ell-1)`, and `y_j` be the shadow at `q_j`. Then

\[
q_j=m_j^*q_{j-1}-1,\qquad y_j=m_j^*y_{j-1}-1,
\quad 0<y_j\le1,\quad 2\le m_j^*\le2N.
\tag{2}
\]

Let `d=den(y_0)` (so `1<=d<=N`), `z_j=d y_j` (integer `1<=z_j<=d`). Multiplying the second recurrence by d yields
\[
 \boxed{z_j=m_j^* z_{j-1}-d,\quad1\le z_j\le d.}\tag{3}
\]

This is an exact finite rational-shadow condition for the REAL primes, including any number of 5-charged rows. No upper bound on `sum v5(m_j^*)`, side roots, depth, or `e` has entered the proof.

## 3. Explicit uniform bound for a prime ascent with bounded shadow

**Lemma (uniform in all multipliers).** Fix `N>=2`. Set

\[
 J_N=2N+\lfloor\log_2N\rfloor,\quad R_0(N)=4N^2,\quad
 R_{j+1}(N)=R_j(N)(2N)^{N(R_j(N)+1)+1}.
\tag{4}
\]

Suppose `q_0<q_1<...<q_t` are odd primes with `q_0<=2N`, `q_j=m_j q_(j-1)-1`, integers `m_j>=2`, and bounded integer shadows satisfying (3) with some `1<=d<=N`. Then

\[
\boxed{q_t<R_{J_N+1}(N).}\tag{5}
\]

**Proof.** Equation (3) gives `m_j z_(j-1)=z_j+d<=2d`, hence every multiplier is <=2d<=2N. Let `A_j=prod_(i=1)^j m_i`. Write `z_0` for the initial shadow integer and `c=d q_0-z_0`. The two recurrences imply
\[
  z_j=d q_j-c A_j.\tag{6}
\]

Discard the initial prime labels <=2N; they are strictly increasing, and the first following prime is below `(2N)^2=R_0`. If all labels are <=2N, (5) is immediate. Henceforth all labels are greater than 2N, and therefore distinct from every prime factor of any multiplier.

Let `S` be the finite set of primes <=2N. Say `s in S` is **saturated at index j** when `v_s(A_j)>v_s(d)`. Saturation is permanent. Call a multiplier edge exceptional if it uses an unsaturated prime. Each `s` can be used while unsaturated on at most `v_s(d)+1` such occasions, so the total number of exceptional edges is bounded by
\[
 \sum_{s\in S}(v_s(d)+1)
 \le2N+\lfloor\log_2N\rfloor=J_N.\tag{7}
\]

Between exceptional edges the saturated set `T subseteq S` is fixed, and all multipliers are **T-smooth**. Put
\[
 g=\prod_{s\in T}s^{v_s(d)},\quad d'=d/g,\quad u_j=z_j/g.
\]

Since every `s in T` divides `A_j/g` and `g|d`, (6) proves `u_j` is an integer in `[1,d']` and `u_j=d'q_j-c(A_j/g)` is **T-free** (not divisible by any s in T): `d'` and `q_j` are prime to `s`, while `A_j/g` is a multiple of s. Within the block,
\[
  u_{j+1}=m_{j+1}u_j-d',
\]

with T-smooth `m` and T-free `u`. For a fixed target `u_{j+1}`, the equation `u_{j+1}+d'=m u_j` identifies `m` as the whole T-smooth part and `u_j` as the T-free part. **Every state in the directed graph on `[1,d']` has at most one incoming edge.**

A finite directed graph of indegree <=1 allows a walk either with no repeated states, or with an initial cycle, possibly followed by a nonrepeating exit tail; it cannot enter an existing cycle from outside. The cycle length is <=d'. Along its repeated multiplier word the prime ascent has a fixed integral affine period `q -> Mq-C` with `M` T-smooth. Since its first real prime `q_* >2N` is prime to M, this is a permutation modulo `q_*`. Its orbit from zero returns to zero within `q_*` periods. If that many full periods were realized, a larger prime on the actual path would be divisible by `q_*`: impossible. Thus any regular block has fewer than `d'(q_*+1)<=N(q_*+1)` edges. Its prime labels grow by factors <2N per edge.

There are at most `J_N` exceptional edges and `J_N+1` regular blocks. Starting at a prime <`R_0`, a regular block and a subsequent exceptional edge produce a prime less than `p (2N)^{N(p+1)+1}`. The increasing map in (4), iterated `J_N+1` times, bounds all blocks (including empty ones), giving (5). This is a genuine all-size bound. QED.

The lemma in fact holds for *any* integer multiplier >=2 and odd prime ascent with its integer shadows, not only plus-closed E paths. The prime `5` or any fixed small prime can be included in the finite starting prefix, but not in the regular post-threshold block. For an E path all real primes automatically exclude 5.

## 4. Root bound independent of e

Combining section 2 and the lemma proves:

\[
\boxed{D_\gamma\le N\implies r<R(N):=R_{J_N+1}(N),\qquad N\ge2.}\tag{8}
\]

No bound on e or any other exponent is needed. By the previous exact prime forests the statement holds for any actual E source root and any chosen full path from that root.

A non-effective alternative is shorter: for fixed N there are finitely many possible starting leaf primes and rational shadows. The multiplier bound gives a finitely branching reverse tree. An infinite branch would force `\sum_i 1/A_i=y_0` by the bounded shadow, hence the normalized limit of its prime ascent would be `q_0-y_0`, rational. The inherited unrestricted prime-ray irrationality theorem excludes this. König's lemma yields a finite tree. Section 3 makes the conclusion explicit without relying on a computability assertion from compactness.

## 5. Main equivalence for a uniform dyadic exponent bound

Let `R_2(E)` denote the ordinary true root primes dividing `2^a+1` in an actual (E). For each root r define
\[
 d_*(r)=\min_{\gamma\text{ complete path from }r}D_\gamma,
 \qquad D_2(E)=\max(\{2\}\cup\{d_*(r):r\in R_2(E)\}).\tag{9}
\]

(The path minimum exists since the true root is finite and its descendant labels decrease; if `R_2` is empty, `D_2=2`.) This is the same intrinsic statistic called `D(E)` in the immediately preceding global-denominator report.

**Theorem (all exact E, all e).** For every N>=2,
\[
\boxed{D_2(E)\le N\implies 2^a+1\le25\,R(N)! .}\tag{10}
\]

Proof. Choose for every r a path realizing d_*(r). Equation (8) gives r<R(N). Unique ordinary source supply forces the binary source to have the exact decomposition
\[
 2^a+1=5^c\prod_{r\in R_2(E)}r,
 \quad c=v_5(2^a+1)\le2.\tag{11}
\]

The bound `c<=2` follows without any H2 filter: if 125 divides the binary source, the order of 2 modulo 125 implies `a=50(odd)`. Then 41 and 101 are distinct ordinary binary-source primes (both divide `2^50+1`, and hence `2^a+1`). Both row factors 42 and 102 are divisible by 3, contradicting 3's unique ordinary supplier. Since distinct r<R(N), their product is <=R(N)!, giving (10). This includes the empty-root case. Hence an explicit exponent cap is `a<log_2(25 R(N)!)`, irrespective of e.

Conversely, for any class of actual (E) configurations with `a<=A` for a fixed integer A, all binary roots r belong to the finite set of divisors of `2^j+1`, `1<=j<=A`. Each r has its intrinsic finite ordinary descendant tree determined by its prime factorizations of `p+1`, so the finitely many possible `d_*(r)` are bounded independently of e. Thus:

\[
\boxed{\sup_{E\in\mathcal C}a(E)<\infty\ \Longleftrightarrow\ 
\sup_{E\in\mathcal C}D_2(E)<\infty}
\tag{12}
\]

for **any** collection `C` of actual exact E balances, including the *literal assigned H2 class*. The equivalence has no fixed-e hypothesis. It does not establish either uniform bound.

### Companion five-source consequence and two-color finiteness criterion

Define `R_5(E)` as the ordinary true roots dividing `(5^e+1)/2`, and define `D_5(E)` by the same minimum-then-maximum terminal-denominator rule as (9). Since `5^e+1` has EXACTLY one factor 2, has no factor 5, and every ordinary source prime is squarefree under (E),
\[
 5^e+1=2\prod_{r\in R_5(E)}r.
\]
Applying (8) to the five-source roots immediately yields
\[
 \boxed{D_5(E)\le N\quad\Longrightarrow\quad 5^e+1\le 2R(N)!}\tag{13}
\]
with no bound on a. Conversely, bounded e makes `D_5(E)` bounded by its finitely many intrinsic root trees. Thus for any collection of actual E balances,
\[
\boxed{\sup_E e(E)<\infty\ \Longleftrightarrow\ \sup_E D_5(E)<\infty.}\tag{14}
\]
Combining (12) and (14), **both** terminal denominator statistics uniformly bounded if and only if both exponents a,e are uniformly bounded. For an exact E family, bounded a,e also means finitely many configurations, since the two finite source integers and their intrinsic ordinary descendant closures determine every prime of P. Hence
\[
\boxed{\mathcal C\text{ finite}\ \Longleftrightarrow\
\sup_{E\in\mathcal C}\max(D_2(E),D_5(E))<\infty}\tag{15}
\]
for a class of distinct exact E configurations. This is a characterization of the remaining quantitative obstruction, **not** a proof of the boundedness on the right. In particular it does not settle the full Erdős problem for arbitrary odd prime-power exponents, which need not have ordinary valuation one.

**Strong contrapositive.** If `a_j -> infinity` through exact E configurations, then `D_2(E_j)->infinity`: for every fixed N, eventually some binary root r_j has **all** its complete path terminal denominators greater than N. The conclusion applies regardless of whether `v2(a_j)` stays bounded or tends to infinity, and regardless of the behavior of e_j. It therefore subsumes the earlier Fermat-only terminal-denominator escape as a necessary condition, while that earlier result has separate local Fermat-congruence information.

## 6. Example data and exclusions

Small known exact E solutions give `D_2=2` for 60 (`a=2,e=1`, binary source 5), `D_2=4` for 87360 (`a=6,e=1`, binary source 5*13), and `D_2=40` for 146361946186458562560000 (`a=18,e=4`, binary source 5*13*37*109). The latter binary root paths have terminal denominators 4, 10, 40 respectively. The corresponding five-source statistics are `D_5=2,2,40` for these three examples. They are outside the assigned H2 range e>=41 and do not prove any large-exponent claim.

This proof uses no finite numeric prime cutoff in the mathematical statements: `2N` is an explicitly quantified function of the assumed terminal bound N. Finite regression cannot establish (8) universally. The 2026-12-08 independent `two-path-witness` proof and `SMOOTH_PRIME_RAY_IRRATIONALITY.md` should be credited for their finite-state idea; the present new proof removes the five-charge hypothesis from the complete E root and upgrades the prior fixed-e reduction to the exact H2 equivalence. No percentage or solved/accepted status is claimed.

**Remaining tasks**: derive a uniform bound on `D_2(E)` from (E), or an entirely different mechanism for an absolute a bound; control source cofactors and growing side-prime trees/charged branches; prove either official structural child (uniform leaf count or internal-exception count at bounded leaf count). This report proves neither child. Before any formal submission the exact original reduction and official checker must be run with Lean's version pins and kernel/axiom audit.

## References

- [Research workflow](../../../RESEARCH_WORKFLOW.md), current all-research policy.
- [Previous global terminal denominator theorem](../global-denominator-finite-windows-20261209/PROOF.md).
- [Prime-ray irrationality](../../Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md), sections 2–4.
- [Finite smooth-state path bound](../two-path-witness-20261205/PROOF.md), section 2.1.
- [Fermat five-adic fork bound](../fermat-five-adic-forks-20261209/PROOF.md).
- [Assigned H2 Lean statement](../h2-further-proof-20261207/TARGET_H2.txt).
- [Merged Left to Solve reduction PR #169273](https://github.com/lefttosolve2/open-math-agents/pull/169273), conditional two-child reduction.
- [Erdős 1052 original](https://www.erdosproblems.com/1052), [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean).
