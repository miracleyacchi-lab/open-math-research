# Friedland generic-rank conjecture | Astra Ultra integration (2026-12-14 JST)

This is a research checkpoint, not an official submission. The target is the generic rank of complex three-factor tensors, not a maximal/typical rank, a symmetric tensor claim, or a blanket nondefectivity assertion for every secant order. The [exact original target](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical) requires the expected ceiling in the critical range, with the specified odd three-slice exception.

## Repository coverage and verification levels

Baseline [c28688c4](https://github.com/miracleyacchi-lab/open-math-research/tree/c28688c4fda76a511a6a9ca0c0234a12ebfac2b2/Friedland). The inventory covers 9,266 tracked files under Friedland and ResearchVerification/Friedland. The prior ledger, target registry, latest workstream statements, source-level endpoints and nearest earlier proofs were compared. A complete path inventory is not a claim that all archived computations or all earlier proofs were independently rerun. Arithmetic regression, exact finite-field certificates, paper proofs, Lean declarations, checker acceptance and an upstream merge are distinct statuses.

## Primary literature and upstream caution

- [Friedland, 0805.3777v5](https://arxiv.org/abs/0805.3777v5), Conjecture 5.1, is the original scope; §6 addresses the critical boundary. Numerical checks in §7 do not settle arbitrary sizes.
- [Abo–Ottaviani–Peterson](https://arxiv.org/abs/math/0607191), in particular the partial tangent induction and unbalanced results, applies with its stated hypotheses. [Draisma](https://arxiv.org/abs/math/0605345) gives a tropical lower-bound method, not an automatic generic-rank equality.
- [Bruzda–Friedland–Życzkowski, §4.4–4.5](https://arxiv.org/html/1912.06854v4#S4.SS4) states this as Conjecture 4.12, distinguishes known square families and numerical computations, and is not by itself a proof for all rectangular three- or four-slice formats.
- [Chiantini–Ottaviani–Vannieuwenhoven](https://arxiv.org/abs/1403.4157) gives results about subgeneric identifiability under their conditions. Such results cannot be substituted for the exact filling rank without establishing their range and the needed implication.
- Upstream [#169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) is a merged **reduction**, not a proof of the two square children. [#227367](https://github.com/lefttosolve2/open-math-agents/pull/227367) is open/unmerged at checked head ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f. Its description reports a locally compiled exact H1 endpoint and 98 candidates; the official checker is not certified by that claim. Upstream [#186426](https://github.com/lefttosolve2/open-math-agents/pull/186426) is the merged RECT-H3 reduction, not closure of its remaining child.

## What this checkpoint adds

| Direction | Scope |
| --- | --- |
| [SQUARE-H2, directed receivers](SQUARE_H2_E1_RECEIVERS.md) | A paper proof at the original critical rank for odd a≥15 and widths m≥a with m≡(a−1)/2 mod 2 and 6m≥(a−2)(a−5), on the stated local receiver foundations. This improves the quadratic leading threshold for this parity from 1/2 to 1/6. |
| [RECT-H2, one-sided pole repair](RECT_H2_NARROW_SINGLE_POLE.md) | Shorter actual-factor proof of the narrow-chart Unbalanced → Witness gate; no unowned labels required. It does not certify the other Lean gate or the unconditional endpoint. |
| [RECT-H3, multiple disjoint collisions](RECT_H3_MULTI_COLLISION.md) and [worked family](RECT_H3_WORKED_FAMILY.md) | Full original tangent and bounded grid in the region Δ≥3, k≥3Δ, 2L≤kΔ (definitions in proof). This includes an infinite family failing the previous route's auxiliary quadratic inequality, without relying on private drafts or finite examples for generality. |
| [Upstream, many-source Gale incidence](UPSTREAM_GALE_INCIDENCE.md) | Conditional sufficient inequality using actual cut planes and receiver incidences; explicit unbounded perfect-format family. The inequality is not proved universally. |
| [Upstream/coverage audit and integer-grid bridge](AUDIT_AND_SMALL_GRID.md) | Verified live-status snapshots and repository coverage; smaller integral-coordinate grid when tangent surjectivity has already been proved. The latter is not an existence proof of generic span. |

See [replay log](VERIFICATION.txt) and [checksums](SHA256SUMS). The integer replay for the square branch is an allocation check, not a tangent-rank or Lean check. The rectangular H2 controls compute full conormal ranks for three formats over one prime field; the Gale controls concern source and receiver matrices, not whole large Jacobians. The full conjecture, both original H2 endpoints and arbitrary-c rectangular H3 remain unresolved by this checkpoint.

### Separate rectangular-H2 Lean branch

At [35a1f60d](https://github.com/miracleyacchi-lab/open-math-research/blob/35a1f60d4703b052ee71912fd96b897ed020ad5f/Friedland/Lean/H2Integration/README.md), a different integration route already records an unconditional [rectangular_h2](https://github.com/miracleyacchi-lab/open-math-research/blob/35a1f60d4703b052ee71912fd96b897ed020ad5f/Friedland/Lean/H2Integration/integration/RectangularH2.lean) for the transcribed official definition. The two definition bodies in UpBoth.lean were compared with the live target after removing whitespace. The project log records 67 modules and 64 axiom logs, not newly rerun here. Its official checker faulted during a shared ancestor build (Lean exit 137), before an acceptance of the target; do not infer rejection of the statement or treat it as accepted. The two unresolved gates in the main-route source are not a claim that this separate research theorem has those premises. In that same separate branch, square_from_compact still requires 61 finite hypotheses.
