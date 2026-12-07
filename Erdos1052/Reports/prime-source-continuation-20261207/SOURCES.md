# Sources, exact scope, and reproducibility

2026-12-07 JST. The starting research snapshot is `1762870128a1b99e1c045990fb5279046d46560a` of [miracleyacchi-lab/open-math-research](https://github.com/miracleyacchi-lab/open-math-research). The starting Erdős ledger blob is `749a137abca7fd3027629119612f050fe489c2ac`. No change to `Erdos1052/` was present between that snapshot and the subsequently fetched main `706d033` at the prepublication comparison. The eventual publication uses a fresh main and preserves concurrent work.

This continuation inherits the earlier [literature audit](../source-completion-review-20261207/LITERATURE.md). It does not convert that audit's unavailable items into completed reads. Each mathematical manuscript contains its actual full-read and targeted-comparison record. [SOURCES.json](SOURCES.json) fixes the bytes of selected local inputs; inclusion there is not an assertion that every input was reread line by line by every reviewer. Neither document claims exhaustive worldwide coverage.

### Concurrent addition read before publication

During the final fresh-ledger check, main advanced to `cb824586580ec1560e7fb1cb5686d1f0515a6f49` and the Erdős ledger acquired the `prime-axis-lock-20261207` entry, changing its blob to `35c4ff149c1a31ebe7d0bcf371ee7906bfca3fb6`. The original ledger was an exact prefix of this new version. Root read the entire new entry and the [condensed proof](../prime-axis-lock-20261207/PROOF.md), blob `067f7455533797020e5d66edc49ca126911ea704`, at that immutable commit before saving this continuation.

That parallel report proves an ordinary-source divisor criterion and no-resurrection of active divisor indices under source-color nesting. Under bounded transfer, proper nesting, and bounded successive exponent ratios, it reduces an infinite candidate sequence to a tail `a_j=b*t*q_j` with fixed b,t and distinct fresh primes q_j; it also identifies the migration of fixed positively charged components. It expressly leaves the fresh-prime tail and unrestricted H2 unresolved. These hypotheses do not follow from every H2 family, and the reduction is not a proof that migrating component orders are bounded.

The new root-disk and irreducibility statements here do not establish that missing bound: their degrees and source orders may still vary. Conversely, the prime-axis reduction does not supply a degree bound for the polynomials considered here. The earlier asynchronous-ray note describes its own starting snapshot; this later source is recorded here without presenting it as a result rediscovered by this continuation. Its arithmetic helper candidates and reported CI state were not freshly rerun or independently certified in this continuation.

## Original problem and exact assigned branch

- [Erdős #1052](https://www.erdosproblems.com/1052): finiteness of unitary perfect numbers. Direct retrieval returned an error in this continuation; the search service returned the primary problem-page text, labelled OPEN, with last edit 2025-09-28. Its cached crawl is not represented as a new live editorial update.
- [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean): the retrieved primary repository text states finiteness of the set of `IsUnitaryPerfect` integers. This is distinct from the particular descendant H2.
- [TARGET_H2.txt](TARGET_H2.txt): byte-for-byte copy of the previous report's exact declaration, including both e parities, e>=41 and every original exponent filter. The header identifies the immutable upstream and saved-source locations. It is source data, not a newly compiled Lean proof.

## External mathematical inputs actually used

| Source | Exact role | Reading and verification scope |
|---|---|---|
| J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), 807–836 | Theorem 1.1: nondegenerate solution bound with both arity and group rank retained | Introduction, theorem on p. 808, scalar-group versus tuple-group discussion on p. 810 checked by investigator and reviewer |
| G. D. Birkhoff and H. S. Vandiver, *On the Integral Divisors of a^n-b^n*, Annals of Mathematics 5 (1904), 173–180 | Theorem V, p. 177: primitive divisors for n>2, with the base-2 exponent-6 exception | Original scan, theorem text and page image checked; applications use exponents 2a>=8 and 2e>=4 |
| H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), 119–134 | Theorem 2, equation (1.10), p. 121: Brun–Titchmarsh bound for the squarefree tail | Original author-hosted paper checked independently; no conjectural distribution estimate used |
| J. S. Milne, *Algebraic Number Theory*, version 3.08 (2020) | Definition 8.30 and Theorem 8.31: unconditional Chebotarev natural density | Author notes checked by root, printed p. 147; with the prime number theorem this gives the Li(x) asymptotic over Q |
| Ethan Simpson Lee, *The prime number theorem for primes in arithmetic progressions at large values*, QJM 74 (2023), 1505–1533 | Appendix A, equation (A1): unconditional asymptotic Chebotarev statement | Appendix checked by the local-parent investigator; root's direct published-appendix fetch failed, so root independently used Milne instead. Conditional explicit variants are not used |
| C. R. Wall, *The Fifth Unitary Perfect Number*, Canadian Mathematical Bulletin 18 (1975), 115–122 | Provenance of the actual (a,e)=(18,4) unitary-perfect control | Original introduction and factorization checked; all required rows and equality independently recalculated |
| M. V. Subbarao and L. J. Warren, *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9 (1966), 147–153 | Original definitions and inherited fixed-parameter finiteness background | Previous report contains the fuller theorem audit; this continuation does not present it as a new result |

Direct links:

- ESS: [author PDF](https://arxiv.org/pdf/math/0409604), [publisher](https://annals.math.princeton.edu/2002/155-3/p04), [DOI](https://doi.org/10.2307/3062133).
- Birkhoff–Vandiver: [original journal scan](https://nonagon.org/ExLibris/sites/default/files/pdf/Integral-Divisors-Birkhoff-Vandiver-1904.pdf).
- Montgomery–Vaughan: [author-hosted paper](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf), [DOI](https://doi.org/10.1112/S0025579300004708).
- Milne: [author notes](https://www.jmilne.org/math/CourseNotes/ANT.pdf).
- Lee: [published article](https://academic.oup.com/qjmath/article/74/4/1505/7240642?searchresult=1), [DOI](https://doi.org/10.1093/qmath/haad031), [author arXiv version](https://arxiv.org/abs/2301.13457). Obtaining the arXiv version is not counted as obtaining the published appendix.
- Wall: [original paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B1919CB85AE1D97A7BAD3842B6E2AFB4/S000843950006598Xa.pdf/div-class-title-the-fifth-unitary-perfect-number-div.pdf), [DOI](https://doi.org/10.4153/CMB-1975-021-9).
- Subbarao–Warren: [original paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf).

The bibliographic reference to Zsigmondy's 1892 article in the arithmetic manuscript is not a claim to have reread the complete German original. The readable Birkhoff–Vandiver theorem supplies the primitive-divisor input actually used. No technical conclusion is taken from an unaudited secondary search summary.

## New elementary proofs and inherited results

The leaf-sensitive root disk, its extension to charged specializations at U=5, and the prime-evaluation irreducibility argument are proved directly in [continuation_positive_check.md](continuation_positive_check.md). No new external theorem is used for these results. The earlier [root-disk-residual](../root-disk-residual-20261205/PROOF.md) and [simultaneous-compression](../simultaneous-compression-20261204/PROOF.md) reports already use prime evaluations at larger moving scales; the new report explicitly compares them with the actual evaluation point 2.

The leading coefficient identity is proved in [continuation_global_arithmetic.md](continuation_global_arithmetic.md). Its positive-real-root propagation ingredient is inherited. The exact row group and source independence statements are proved there, with the specified primitive-divisor input.

The prescribed-core result in [continuation_source_obstruction.md](continuation_source_obstruction.md) extends the existing [local-root-witness construction](../local-root-witness-obstruction-20261207/PROOF.md) by imposing the fixed forest's root conditions. It is not described as an unrelated new analytic method. The subsequent [full-closure density note](continuation_closure_final_attack.md) uses finite conditional residue distributions and a second-moment estimate, with the order of limits explicit.

The asynchronous-ray note [continuation_prime_rigidity.md](continuation_prime_rigidity.md) preserves the restricted nested, fixed-transfer, bounded-leaf hypotheses. The stronger existing [recurrent-path obstruction](../recurrent-path-obstruction-20261204/PROOF.md) was recovered rather than reinvented. The transcendence facts are attributed to the inherited Ridout argument; no fresh proof or formalization of Ridout is claimed. The new fixed-rational-form strengthening needs only the elementary irrationality argument.

The whole-H2 equivalence with the two canonical hub budgets is inherited from [PSEUDOFOREST_BALANCE.md](../global-budget-20261204/PSEUDOFOREST_BALANCE.md). No new proof of the required universal budget deficit is claimed here.

## Reproduction commands and what they verify

From this report directory:

```bash
python3 continuation_prescribed_core_verify.py
python3 continuation_algebra_check.py
```

The first command uses only the Python standard library and replays the saved recursive full Lucas certificates and exact arithmetic. It proves primality of the 215 recorded primes, checks the 25 local controls, and independently expands their closures. It does not infer an infinite family from the finite examples.

The second command requires SymPy. It checks finite valuation matrices, the free-polynomial identities and carries, and the actual Wall example. SymPy proposes the small factorization data in that script; prime factors are checked independently by trial division and multiplication. Neither command is a proof of a uniform H2 bound.

The generator `continuation_prescribed_core_check.py` is provided to reconstruct the finite sample records. It also requires SymPy. Certificate replay, not a probabilistic primality oracle, is the final test for retained primes.

The complex-root disk and irreducibility theorems are arbitrary-size inductive proofs, independently reviewed in [continuation_root_disk_review.md](continuation_root_disk_review.md). Finite numerical root sampling is not used as their proof. No Lean executable or Lake was run in this continuation; there is no new kernel acceptance or official submission.

## Independent review files

- [Rank, coefficients, free polynomial, and Wall control](continuation_rank_review.md).
- [Root disk and fixed-point irreducibility](continuation_root_disk_review.md).
- [Prescribed-core parent and squarefree tail](continuation_parent_review.md).
- [Full-closure density and uniformity over e](continuation_closure_review.md).
- [Asynchronous rays and arbitrary fixed rational forms at the same two places](continuation_ray_review.md).

The root-disk review records contributor provenance: the initial disk proof, charged extension, and prime-value factor argument were developed collaboratively and then cross-checked. Their collaboration is not represented as three independent discoveries. The reviews validate the stated scope; they do not certify global novelty, full formal verification, or a solution of Erdős #1052.
