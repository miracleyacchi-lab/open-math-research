# Source and overlap audit

Date: 2026-12-08 JST. This is a targeted continuity and mathematical audit,
not an assertion of an independent reproof of every archived report or a
complete worldwide literature search.

## Session baseline

Repository: miracleyacchi-lab/open-math-research.

| Item | Exact observed version |
|---|---|
| Starting main | 74cb66dccec67b01e666f8660562bac6dd19871e |
| Entire starting ledger | fdf750f225abd81c82bc9969708595495a4f0fb6; 1,412,664 text characters retrieved |
| Literal H2 declaration | b9ea54b770ec502f2dc5884bfa3e4178546b9985 |
| LEDGER_SOURCE.txt | 2af18641bc79b67323f67bc34727402349b5560e |
| RESEARCH_WORKFLOW.md | 31654a76c02d8d9d5108cc31f32268eb530e61c2 |
| VERIFICATION.md | bcec3ec0a1c0ed584594f683baf2ca583a594cfb |

The entire ledger was retrieved and searched. Relevant original proofs were
read, including earlier records rather than only the newest appendices.
The original e filters include both parities: the implication concerning
Odd e does not impose Odd e as a separate premise. The target file was
verified byte-for-byte by its Git blob hash.

## Primary internal reports used

| Original report | Immutable evidence and use |
|---|---|
| [Cyclotomic active-factor rank](https://github.com/miracleyacchi-lab/open-math-research/blob/30845a8933dce8f0512246d144537e1009dcb519/Erdos1052/Reports/cyclotomic-active-rank-20261208/PROOF.md) | Blob a3e05d7b9ba935385893c8d0f0ce41b15d9dfbe7. Full text independently audited: signed binomial rigidity, adjacent clusters, full rank, common scale, adaptive activation. |
| [Earlier coefficient norm and mixed concentration](https://github.com/miracleyacchi-lab/open-math-research/blob/74cb66dccec67b01e666f8660562bac6dd19871e/Erdos1052/Reports/large-target-balance-20261204/CONCENTRATION.md) | Blob 764d04eaa631525f2b079f34256546afcad28943. Already establishes a forest-size-independent coefficient norm with error r log2+2r, and stronger asymptotic mixed-charge fractions in its stated scopes. The present exact factor refines this; size independence itself is prior. |
| [Self-dispersion](https://github.com/miracleyacchi-lab/open-math-research/blob/74cb66dccec67b01e666f8660562bac6dd19871e/Erdos1052/Reports/large-target-balance-20261204/SELF_DISPERSION.md) | Blob 6af288ae3bf0687a245e8b4eb93591685e5a0a67. Elementary full-source finite bounds for every rank and either base, and sharp individual half-row bounds. The new manuscript's Section 4 is weaker, so it is an interface check only. |
| [Signed truncation frontier](https://github.com/miracleyacchi-lab/open-math-research/blob/20774f80034b99156620b1520e2272a70648a97a/Erdos1052/Reports/signed-truncation-frontier-20261204/PROOF.md) | Blob 01831429b1832bcff0fbd804354058c9438c5293. Section 5 already proves W_k+w_k<=e and W_k<=(1-2^-k)e for all five-source ranks, and e<=X product(1+n_i)<=X2^K. Read in full and retained, not rediscovered as new. |
| [Cumulative charge frontier](https://github.com/miracleyacchi-lab/open-math-research/blob/ce87287bfd46a20ea4c0a801fb0faae7508406db/Erdos1052/Reports/cumulative-charge-frontier-20261204/PROOF.md) | Blob df4d6e628a7869b2fc99d17b04299f91d382373e. Ledger and independent historical reviewer retain stronger strict/odd-e rank refinements and specialized active-path norm. Not claimed freshly independently reproved in full by the root. |
| [General mass cuts](https://github.com/miracleyacchi-lab/open-math-research/blob/74cb66dccec67b01e666f8660562bac6dd19871e/Erdos1052/Reports/large-target-balance-20261204/MASS_CUTS.md) | Blob b95236830d751e816812f2b8ad54c258711e8e6f. General repeated-base supply and fixed-deficit bounds; checked against an exploratory harmonic route, which was dropped as weaker in H2. |

Relevant earlier ledger entries on local primitive-index caps, root disks,
marked mass, direct-source rank, and common-scale methods were also compared.
Some of those older results can be stronger for the full primitive index n;
the present one-mark statement only bounds m=n/rad(d).

## Rediscovery controls and actual increment

1. The individual-row half bound is old and not a new result.
2. A proposed harmonic refinement of SELF_DISPERSION was mathematically
   valid but weaker than the later exact all-rank five-source theorem; it
   was not retained as a new theorem.
3. The concentration corollary in PROOF.md Section 4 verifies the new norm's
   connection to the rank method. It is explicitly weaker than earlier
   concentration statements and is not counted as a new achievement.
4. The precise norm factor 2^(r-ell)3^ell and its short induction refine the
   prior O(r) norm. The older 2^N norm may still be smaller in some cases;
   taking the minimum preserves it.
5. The main new analysis is the coefficient ceiling for arbitrary active
   subsets of the primitive Möbius representation containing the top
   exponent, and its exact all-packet sum. This extends the initially
   considered divisor-core ceiling. It does not prove all combinations
   with other arithmetic relations ineffective.
6. The one-mark primitive common-scale inequality removes artificial
   factor-count dependence in that particular formulation. It is not a
   blanket improvement on earlier local-order estimates.

No worldwide priority claim is made for elementary determinant, norm, or
Euler-totient identities.

## External context

The [Erdős Problems 1052 index](https://www.erdosproblems.com/1052) was freshly
searched and indexed as open. Direct opening of that page failed in this
session; that failure is not substituted for a successful page read.

S. W. Graham, [Unitary Perfect Numbers with Squarefree Odd Part](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf),
Fibonacci Quarterly 27 (1989), 317-322, was freshly retrieved in full.
Its theorem classifies the squarefree odd-part case. It does not supply the
unrestricted repeated-five exponent bound required here.

The previous primary-source literature audit, blob
140db5f45620d39012c9a2317920b06208f47f2c, was retrieved in full. Its scope
distinctions for Subbarao-Warren, Wall, DeBoer, Hargrave, and the reported
Maciejewski proof issue are retained as earlier audits. Those individual
papers were not all newly reacquired in this continuation.

The proofs in the present report use elementary forest cancellation,
coefficient norms, integer exponent gaps, Cramer's rule, and Euler's totient
identity. No unverified external finiteness theorem is imported.

## Concurrent work preserved at publication

Before saving, main had advanced to 5f11913baf8b313257d29cd663e124689ff8f4a1 and the ledger to b99707f80b769c6c7f4fd8783c6a8d376757611b. The entire older ledger remains its prefix. The concurrent antichain-quotient-projection proof was fetched in full at that commit (blob b59982fdfbc29a3b1e5f468034d34b899694e4cd). It gives an antichain partial-evaluation norm and handles degenerate odd-quotient projection. The present coefficient norm permits nested marks, and the aggregation ceiling is a different scalar limitation. No blanket numerical superiority is claimed. The concurrent report, active Lean import, and all other base-tree files are preserved by the publication tree.
