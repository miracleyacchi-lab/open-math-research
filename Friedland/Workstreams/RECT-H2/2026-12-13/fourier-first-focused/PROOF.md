# RECT-H2 — first Fourier focused frontier (2026-12-13 JST)

Exact target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2; definition blob e14cfa345c4ce68b585750a8d302e50e45d18b4e.
Canonical proof 2c864453cf1c21eb6a62743121b5834ac26ce89e §2(a); pinned source cdf0c916c12772c4d259d2aad4864ec9f3d29635 §2. The original finite-period minimum argument is preserved. No alternate geometry.

The previous focused BinaryDetector / DirectCapacity check (run 49101828455, head 3d4d6872ea66de98dc04afd57eed20b9bed0ab0e) completed successfully. Advance the independent Fourier frontier rather than accumulate additional uncompiled dependent code.

| Original paragraph | Lean declarations | Status at publication |
|---|---|---|
| crossing exchange, preserve admissible band and total displacement, strictly decrease square sum | FourierUncrossing.uncross | first focused check pending |
| sufficiently large weight converts lexicographic costs | FourierUncrossing.weighted_cost_lt | first focused check pending |
| determinant products, forbidden permutation contributes zero | FourierMinor.matching_product | first focused check pending |
| unique least term has sign coefficient | FourierMinor.coeff_det_of_unique_min, det_ne_zero_of_unique_min | first focused check pending, conditional on unique minimum |
| periodic finite swap and ordered-window uniqueness | previous local drafts FourierCyclicSwap, FourierCyclicOrder | deliberately not activated until the independent frontier passes |
| density Hall bound and Fourier basis conversion | canonical §2(a), cdf0c916 §3 | not formalized here |

The two active files reproduce the previous local drafts. FourierUncrossing retains only the two declarations used by the finite-window implementation; the earlier integer-indexed draft remains in the local archival ZIP, and no previously active source was removed. The two unused admissibility hypotheses are still present positionally with underscore names. FourierMinor uses the pinned Mathlib coefficient theorem and determinant expansion; hmin is an explicit local premise and must later be discharged by cyclic order. All five theorem names are recorded for strict audit by the existing dynamic verifier. This commit only advances the route-specific focused frontier. No verified theorem has been split or deleted.

DAG: FourierUncrossing + FourierMinor -> finite cyclic swap/order -> matched minor -> Hall density and Fourier transform -> free maximal rank -> CastlingIdentity -> structured three-products -> canonical §§3–5 actual secondary repair -> §6 gluing / exact bounded grid. The outside residual gate remains independently necessary. Neither the official theorem nor its acceptance is claimed.
