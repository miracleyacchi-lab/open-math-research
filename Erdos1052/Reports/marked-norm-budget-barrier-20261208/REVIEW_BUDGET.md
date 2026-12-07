# Independent release review: concentration and aggregation

Reviewer role: packet-budget subagent, 2026-12-08 JST.

Reviewed manuscript: `PROOF.md`.
Reviewed SHA256: `d5c023d38a10851676e8aa538666b4790aa5b2a0140ef6447624f227c3181c62`.

Scope: independent review of Sections 4 and 6, their use of Sections 1-3, comparison with the inherited concentration record, and exact controls against the three known balances. This is a paper review, not Lean or official-checker acceptance.

## Verdict

**Release PASS for Sections 4 and 6 at the SHA above.** No missing bound on the cross charge, number of vertices, or exponent radical was found. The historical-attribution requests from the earlier draft review are resolved: the introduction and Section 4 explicitly attribute the earlier forest-size-independent norm, stronger finite self-dispersion theorem, and exact all-rank five-source bounds. Section 4 is now correctly labeled a weaker interface check and is not counted as new progress. The stronger all-active-subset aggregation theorem was independently checked after the final revision.

## 1. Concentration calculation

The full-source polynomial has norm at most `KT+1<2KT`. The nonempty marked forest ensures `KT>=2`. Thus

    J_full=ceil(log_beta(KT))+1

is a valid integral strict norm cutoff for beta=2 or5. Applying the already explained full-rank argument to r independent row variables and the source variable gives `n<=C_r J_full`, with `C_r=(r+1)^((r+1)/2)`.

The exact resource identity is

    T*beta^(S_r)=(beta^n+1)*F(S).

Since both original source exponents are positive, the complementary source's normalized factor is strictly greater than1. The full exact balance therefore yields

    (1+beta^(-n))*F(S)<2,
    KT<2K*beta^(n-S_r).

The ceiling inequality is valid because `n-S_r` is an integer; it does not require that it be positive:

    J_full<=n-S_r+ceil(log_beta(2K))+1.

This proves the stated anti-concentration bound. The cross charge cancels via the exact identity; it is never assumed bounded. In particular the binary two-row constant is6 (`K<=9`), the five-source constant is3 (`K=4`), and the coefficient is `1-1/(3*sqrt(3))`.

The selected five-source heights in this theorem are `v5(p+1)`, not `v2(p+1)` and not the mixed charge. This distinction matters when comparing with earlier concentration claims.

## 2. Aggregation theorem

The proof now covers EVERY active subset containing1, not only divisor-core activations. It also covers `r=0`, since at least the top source factor is active and the dimension is at least1. If the active subset has k elements, at most k-1 prime divisors themselves can be active. Let y0 be the product of `(1-1/q)` over those active prime divisors, z the corresponding product over the missing prime divisors, and sigma their reciprocal sum. The frozen cost includes each missing prime divisor as a distinct term, hence is at least sigma. The estimate

    (C(j+1)/C(j))^2=(j+1)*(1+1/j)^j>=4

is valid for every integral j>=1. It gives `C(r+k)/C(r+1)>=2^(k-1)`. Since `y0>=(2/3)^(k-1)>=2^(-(k-1))`, one obtains `1/C(r+k)<=y0/C(r+1)`. The elementary product bound `1-z<=sigma` and `y0/C(r+1)<=1` then give the displayed coefficient ceiling with the correct inequality directions. Its right side is positive, so replacing alpha by its positive part is justified. No divisibility closure of the active subset is used.

The grouped-mark sentence is understood at fixed dimension: r counts independent variables (groups if grouping is invoked), and the additional degree product decreases the coefficient. Equation18 is stated using the independently selected rows of the theorem; it must not be reinterpreted by replacing a group-variable count with the larger number of row occurrences.

The degree identity is exact: for b a power of2 and d odd, `phi(2*b*d)=b*phi(d)`, and summing over d|u gives the host exponent. The manuscript allows arbitrary active choices and mark counts to vary, and correctly uses their minimum mark count. Source-factor disjointness prevents double counting; the proof makes no unsupported bound on the weights or the marked mass.

The interpretation is suitably limited. The theorem says these particular scalar index contributions cannot exceed the full weighted budget. It still permits the inequalities to be useful if another theorem forces enough resource into a controlled number of marked rows. It does not exclude every possible combination with other arithmetic facts, does not construct infinite prime forests, and is not a counterexample to H2.

The common-scale calculation is correct:

    sum_(d|u) bd/rad(d)
      =b*product_(q^j || u) (1+(q^j-1)/(q-1)),
    sum_(d|u,d>1) bd/rad(d)<=(host-b)/2.

When applying a marked-row theorem, packets with empty ordinary forest must be omitted. Doing so preserves the upper bound. Multiplying by `phi(rad(d))` cannot restore the full degree without multiplying the resource side by the same factor.

The accompanying updated budget checker now includes98721 exact all-active-subset controls from32907 subset profiles, including32876 non-core profiles. Its cardinality optimizer chooses the smallest divisors, since those maximize the removed reciprocal sum, so the20000 constant-mark and4000 mixed-mark aggregation controls optimize over all active subsets, not just divisor cores. Both final executions were byte-identical. These are regression checks; the elementary proof above establishes the universal claim.

## 3. Known-balance controls

Independently reconstructed the two source forests from the prime supports

    (a,e)=(2,1), P={3};
    (a,e)=(6,1), P={3,7,13};
    (a,e)=(18,4), P={3,7,11,13,19,37,79,109,157,313}.

Checked the original integer balance and six exact source identities. Checked all139 nonempty subsets of these forests as independent marked-row selections. All139 concentration inequalities and all139 ceiling inequalities passed. Irrational constants were compared exactly by squaring: if L=n-S_r+kappa, the target is equivalent to `L>=0` and `L^2*(r+1)^(r+1)>=n^2`. No floating-point comparison was used. All three controls lie outside H2.

The earlier `R=1` counterexample to overextending the primitive statement is correctly retained: at `(a,e)=(6,1)`, marking the row7 in binary source65 gives `m=6,T=10`, so `2^m<=2T` would be false. The manuscript excludes it from the `R>=3` theorem.

## 4. Historical comparison

Searched the full retrieved ledger for concentration, marked-mass, joint-charge-elimination, mixed-mark, and unit-signature records. Then independently fetched

    Erdos1052/Reports/large-target-balance-20261204/CONCENTRATION.md

whose content blob is `764d04eaa631525f2b079f34256546afcad28943`.

It already proves `log||P||<=L+r*log2+2r`, independent of total forest size, by pruning and unmarked-chain compression. Its asymptotic fixed-r bound is `1-2^(-r)` for combined charge in the five source, and in the binary source when the direct stopped multiplier is>1 or a root subtree is untouched.

Further original files were independently retrieved:

* `large-target-balance-20261204/SELF_DISPERSION.md`, blob `6af288ae3bf0687a245e8b4eb93591685e5a0a67`: the finite bound `(1-2^(-r))*(n+log_beta(64r))` holds on either source without the separating-factor assumption. Its r=2 constants are already better than the proposed three-by-three-determinant corollary, so that polishing was correctly dropped as a new claim.
* `signed-truncation-frontier-20261204/PROOF.md`, commit `20774f80034b99156620b1520e2272a70648a97a`, blob `01831429b1832bcff0fbd804354058c9438c5293`: Section5 proves `W_k+w_k<=e` and `W_k<=(1-2^(-k))*e` for ALL five-source ranks and both parities, with no logarithmic error. It also gives `e<=X*product(1+n_i)<=X*2^K`. The exploratory harmonic refinement is weaker in this setting and is not new progress.
* `large-target-balance-20261204/MASS_CUTS.md`, blob `b95236830d751e816812f2b8ad54c258711e8e6f`: reviewed the general-base mass-cut scope.

The ledger additionally records stronger strict/odd-e rank refinements and a specialized active-path norm in `cumulative-charge-frontier-20261204/PROOF.md`, commit `ce87287bfd46a20ea4c0a801fb0faae7508406db`, blob `df4d6e628a7869b2fc99d17b04299f91d382373e`. That full proof was not independently reproved in this review.

The final manuscript and SOURCES.md now state these comparisons accurately. The actual retained outputs are the exact norm factor and direct invariant, the arbitrary-active-subset scalar ceiling, and the narrowly scoped one-mark common-scale estimate. No novelty of the general concentration principle, the forest-size-independent O(r) mechanism, or the single-row half bound is claimed.

No claim of an exhaustive independent reproof of the archive or worldwide priority is made.
