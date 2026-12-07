# Fixed-e continuation: source-cofactor cancellation remains the unresolved step

2026-12-07 JST. Investigator `/root/fixed_e`.

## Result

I did **not** obtain unrestricted fixed-e finiteness, a uniform bound on the transfer X, or a proof of the assigned H2. No new finite exponent exclusion was performed. I checked the exact target and pursued the source-prime and source-cofactor information omitted by purely analytic limit arguments. The attempted strengthening does not close the arithmetic gap.

The main strategic conclusion is precise: a bound on the best possible intermediate defect is **equivalent to fixed-e finiteness**, given the already proved bounded-defect termination theorem. Thus obtaining this bound by choosing a clever order of the vertices is not a weaker substitute for the unsolved problem. In the signed source case, every ordering already has an exponentially large forced penultimate defect as a function of a.

The identities below explain why terminal cancellation is the central issue. They are direct deductions from the existing defect identity, not claimed as new global progress or literature priority.

## 1. Files actually read

Local repository snapshot: `adf323564c39540dd8f562672eed03f077ec2d03`.

Read in full:

- `Erdos1052/Reports/h2-defect-embedding-20261207/TARGET_H2.txt`.
- `Erdos1052/Reports/h2-general-proof-audit-20261207/FIXED_E.md`.
- `Erdos1052/Reports/h2-defect-embedding-20261207/deep_fixed_e_attempt.md`.
- `Erdos1052/Reports/h2-defect-embedding-20261207/deep_fixed_e_return_attempt.md`.
- `Erdos1052/Reports/h2-further-proof-20261207/FIXED_E_STRUCTURE.md`.
- `Erdos1052/Reports/signed-all-parity-20261205/PROOF.md`.
- `Erdos1052/Reports/source-path-dyadic-valuation-20261206/PROOF.md`.
- `Erdos1052/Reports/source-path-dyadic-valuation-20261206/LIMIT_SUPPLIERS.md`.
- `Erdos1052/Reports/low-leaf-order-hull-20261206/PROOF.md`.
- `Erdos1052/Reports/direct-root-charge-20261207/PROOF.md`.

Also searched the complete local report corpus for fixed charged vertices, root-source restrictions, pure quotient and charge bounds, source-path height restrictions, rational limits, and existing affine/cut arguments. Relevant excerpts in zero-charge quotient rigidity, root-charge budgets, two-source caps, moving gcd, affine expansion, and leaf-budget reports were inspected. This is a focused audit, not a claim to have re-proved every archived result or reread every cited external paper.

## 2. Exact hypotheses and notation

The assigned target is

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

It seeks one absolute upper bound on the 2-adic exponent for every number satisfying its literal premises. The premise about e being odd is an implication, not the assertion that e is odd. Both parities of e remain included, with e >= 41, 8 not dividing e, and every displayed residue filter unchanged.

For the mathematical analysis, use the broader positive exact equation

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\tag{E}
\]

where a,e >= 1 and P is a finite set of distinct primes other than 2 and 5. Every ordinary prime occurs on the right at most once. Consequently all ordinary factors of the sources and all successors p+1 belong to P, are simple, and have a unique supplier. Write

\[
p+1=2^{h_p}5^{w_p}\prod_{q\in C(p)}q.
\]

The child set C(p) is complete. Strict decrease of the labels gives the two disjoint source forests D2,D5. For a forest S write

\[
H(S)=\sum_{p\in S}h_p,\quad
W(S)=\sum_{p\in S}w_p,\quad
F(S)=\prod_{p\in S}(1+1/p).
\]

At fixed e, the complete five-source forest D5 is intrinsic and fixed, unless its factorization already violates unique supply and the class is empty. Set

\[
Y=H(D_5),\quad X=e-W(D_5),\quad T=5^X/2^Y.
\]

Actual binary forests have

\[
H(D_2)=a-Y,\quad W(D_2)+c=X,\quad
c=v_5(2^a+1),\quad
F(D_2)=\frac{T}{1+2^{-a}}.
\]

For a downward-closed finite prefix S of D2, with root product R(S), define

\[
k=Y+H(S),\quad K=X-W(S),\quad
\Delta(S)=5^K R(S)-2^k.
\]

Every such prefix has positive odd integer defect; the terminal forest has defect 1. These are inherited exact identities.

## 3. Uniform scheduling is equivalent to fixed-e finiteness

For an actual finite endpoint D, let

\[
\mathcal P(D)=\min_{\pi}\max_{S\text{ prefix of }\pi}\Delta(S),
\]

where pi ranges over its bottom-up orderings. There are finitely many such orderings, so the minimum exists. Each ordering uses genuine complete prime rows, and every prefix is closed and has positive defect.

Fix e and hence X,Y. Consider the following statements:

1. There are only finitely many actual exact endpoints at this e.
2. Their binary exponents a are bounded.
3. There exists D0 such that every actual endpoint has an ordering with all intermediate defects at most D0; equivalently P(D) <= D0.

These statements are equivalent.

**(1) implies (2)** is immediate. **(2) implies (1)** uses intrinsic ordinary closure: for each fixed pair (a,e), both source factorizations and every decreasing successor factorization uniquely determine all ordinary primes and rows. There is at most one candidate support P, and it either meets all identities or does not. Finitely many a therefore give finitely many endpoints.

**(1) implies (3)** follows by taking the maximum of P(D) over the finite endpoint set; the empty set is harmless.

**(3) implies (1)** is exactly the existing bounded-defect termination theorem: for fixed X,Y,D0 the entire tree of admissible histories is finite, with no assumed leaf, width, depth, prime, or height cutoff. Every actual endpoint in (3) occurs among those histories.

The same equivalence holds after restricting the endpoints to the literal H2 filters at that e. It also holds at bounded X once the existing fixed-X bound on e is invoked and one takes maxima over finitely many e.

This is a logical diagnosis, not an independent proof of any of (1)-(3). In particular it would be misleading to list (3) as though it were a substantially weaker established objective. The theorem with an assumed D0 is useful, but proving D0 from the full actual source equations is the remaining finiteness problem in another form.

## 4. Terminal cancellation across an arbitrary upper cut

Let S be any downward-closed prefix of an actual binary forest D2, and let U=D2 minus S. Thus U is an upper set, not necessarily only source roots. Put H_U=H(U) and N=2^a+1. Then

\[
\boxed{\Delta(S)=\frac{N F(U)-2^a}{2^{H_U}}.}
\tag{1}
\]

Indeed k=a-H_U, and the existing identity Delta(S)=2^k(T/F(S)-1), together with T=(1+2^-a)F(D2), gives (1). Alternatively, cancel the complete ordinary rows directly. This also shows that N F(U) is the integer 2^{H_U}5^{c+W(U)}R(S).

Since every factor of F(U) is positive and greater than one,

\[
\Delta(S)>2^{a-H_U}\sum_{p\in U}\frac1p
\quad(U\ne\varnothing).
\tag{2}
\]

The strict inequality follows from N>2^a and the positive constant term. It does not imply any upper bound on Delta.

For a subset U of the true source roots, removing exactly those vertices is automatically downward closed. If a is even, every ordinary source root p is 1 modulo 4: the order of 2 modulo p has 2-part at least 4. Hence h_p=1 and H_U=|U|. Formula (1) becomes

\[
\boxed{\Delta(D_2\setminus U)
=2^{-|U|}\left[1+N\left(\prod_{p\in U}(1+1/p)-1\right)\right].}
\tag{3}
\]

The direct or row five-charges do not appear in this expression. They canceled exactly; it is invalid to interpret every large downward return as requiring additional five-charge.

For a singleton U={p},

\[
\boxed{\Delta(D_2\setminus\{p\})=\frac{1+N/p}{2}.}
\tag{4}
\]

Every bottom-up ordering ends at some true source root. Thus, when a is even and the binary forest is nonempty,

\[
\boxed{\mathcal P(D_2)\ge\frac{1+N/p_{\max}}2,}
\tag{5}
\]

where p_max is the largest ordinary binary source root. This makes the terminal cofactor explicitly unavoidable. A scheduling cap D0 would require p_max >= N/(2D0-1), whenever the class is nonempty.

For signed exponents a=2s, s odd >= 3, the known coprime factorization

\[
N=(2^s-2^{(s+1)/2}+1)(2^s+2^{(s+1)/2}+1)
\]

gives p_max <= 2^s+2^{(s+1)/2}+1. Therefore

\[
\boxed{\mathcal P(D_2)\ge2^{s-1}-2^{(s-1)/2}+1.}
\tag{6}
\]

This is exactly the earlier forced-peak conclusion, now placed inside the quantified equivalence of Section 3. It is not a new exclusion. The large term in (6) is canceled by the equally large cofactor in the final identity 1=2 Delta_pen-N/p. Their equal growth creates no contradiction.

The arbitrary-cut formula (1) does not improve this situation. It expands the same exact source equation across a larger block and retains the large factor N. Dropping that factor or treating different large terms as independent would lose the cancellation one needs to control.

## 5. Source-order and limiting-forest routes examined

### 5.1 A source root has small own height; internal heights are unrestricted

Every binary source root has h <= 2. If a is even then h=1. If a is odd, the supplementary quadratic character of 2 restricts its residue to 1 or 3 modulo 8, giving h=1 or 2. This valid restriction does not pass to all its internal descendants.

For a fixed path q=p0,...,pm ending at a genuine source root, the exact dyadic spectrum report controls v2(pm-1) in terms of q and the fixed odd path cofactors Ci=5^{wi}Ji. Its bound does not depend on the individual variable hi, but it still depends on path length and sibling products. At bounded X and growing v2(a), some low-leaf path must have growing length or sibling product. Neither is bounded by fixing e. In the bounded-v2(a) branches, the relevant root order can instead grow through its odd part, which the dyadic estimate does not control.

Thus the source-root height restriction and the exact dyadic spectrum do not replace the intermediate-defect hypothesis.

### 5.2 Charged labels may escape; a stable child need not have a stable supplier

At fixed e, real-product compactness gives an infinite genuine-prime limit with unique supply, total five-charge at most X, and abundance T. The limit can contain fixed primes whose actual parents tend to infinity. It can also contain infinite parent rays, and different limit components may merge at moving ancestors in every finite host.

These distinctions were checked against `LIMIT_SUPPLIERS.md`. They invalidate a proposed shortcut in which the finite set of surviving charged vertices is used as though it bounded the actual source roots or all source-root orders. A low leaf with unbounded true ancestor order need not have a fixed infinite chain: a moving parent can occur at finite depth.

The escaping five-charge kappa is a nonnegative integer. Real convergence does not force kappa=0. The direct-root-charge report already proves that odd-a divergence requires escaping charged roots; its kappa=1 residual prime-power family is not excluded. No extension to all even-a families was obtained here.

An exact arithmetic control shows that even a plus-power source expression does not repair this continuity failure. For n >= 0 put R_n=(2^(20n+2)+1)/5 and u_n=2^(20n)/R_n. Since 2^20=1 modulo 25, the numerator defining R_n is 5 modulo 25; hence R_n is an odd integer coprime to 5. Therefore v5(u_n)=0 for every n, while

\[
u_n=\frac5{4+2^{-20n}}\longrightarrow\frac54,
\]

whose 5-adic valuation is 1. Primality, complete descendant forests, and exact E are not asserted for R_n. This is only a precise counterexample to inferring the limiting 5-adic numerator from real convergence plus the displayed source shape. Genuine-prime completion constraints would have to supply a further theorem.

### 5.3 More than one prime ray remains a genuine obstruction

If the limit has finitely many leaves, its high part is eventually a finite collection of pure unary rays, and rational total abundance requires at least two infinite components. Single-ray irrationality therefore cannot finish the proof. The nested-ray relations use one-sided coordinate convergence and cannot be applied to arbitrary incomparable supports. Products of coordinates may approach a rational value much more accurately than each coordinate because of opposite signs; the signed source factorization supplies an exact coprime integer illustration of that algebraic cancellation.

If the limit has infinitely many leaves, all but finitely many are pure Mersenne-prime leaves. Their distinct exponents and the uniform tail estimate bound their total reciprocal contribution but do not bound their count. No theorem excluding the resulting rational target for genuine source-approximable forests was established.

## 6. What would constitute the needed advance

One needs a restriction that uses genuine primality, unique ordinary supply, and the actual terminal source equations simultaneously. For example, either of the following, if proved without auxiliary caps, would address the fixed-e problem:

1. A theorem excluding an infinite genuine-prime local limit of abundance T whose every finite prefix admits arbitrarily large exact terminal completions with the fixed five-source forest.
2. A theorem directly bounding the source-cofactor cancellations in (1) for actual terminal forests, strong enough to imply a bound on P(D), on the true ancestor orders of the finite low-leaf alphabet, or directly on a.

These are descriptions of the missing theorem, not assumptions used in this report. Excluding all rational-abundance local forests would be a stronger sufficient assertion; it is not known equivalent to H2, and source approximability must not be discarded when trying to prove it.

Continuing to optimize a defect bound while assuming it, to assume a bound on the number of rays or pure leaves, or to append more finite source exclusions does not address this missing quantifier. I recommend keeping the fixed-e task concentrated on the arithmetic of actual terminal completions. This investigation did not prove the required restriction.

## 7. Verification and preservation

All deductions in this note are elementary consequences of the displayed exact equations and the explicitly cited existing termination theorem. No external source theorem beyond the already archived results was imported. No finite scans, new Lean invocation, kernel acceptance, official submission, GitHub mutation, or change of target was performed by this investigator.

The pure-unary final return in the known exact E(18,4) control, Delta=3543 -> 1 through 37=2*19-1, was read from the existing complete verification record. It was not rerun or counted as a new calculation here. It lies outside H2 because e=4.

This report records an unsuccessful general proof attempt and a precise reason to avoid treating scheduling as a weaker resolved step. It does not increase the claimed completion status of H2 or Erdős #1052.
