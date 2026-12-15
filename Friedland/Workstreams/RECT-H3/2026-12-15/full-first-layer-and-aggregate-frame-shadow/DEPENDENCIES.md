# First-layer aggregate shadow and low-d junction: pins and status

Base miracleyacchi-lab/open-math-research at f365461f461b6ee9371d49c8a32fa70b0e8183e0. The following Git blob SHA-1 values were read directly at that commit.

- `ce60231807e53e197fd3cd7c1a4c71a4fe1a6fe1` `Friedland/Research/2026-12-04/multiple-cut-gale/PROOF.md`
- `4e370fc28a8264731b8e5bf8038393db13f7fd6b` `Friedland/Research/2026-12-04/full-normal-sums-gale-period/PROOF.md`
- `4de565990520edde8b14b77e31254b919ff88e09` `Friedland/Research/2026-12-06/receiver-dominance-period/PROOF.md`
- `d97d14734e2917d57cc8fc99f029f05905dcbd59` `Friedland/Research/2026-12-06/multi-receiver-fractional-gale/PROOF.md`
- `3b6359749e19bfc694952df8230d97684e47b4c5` `Friedland/Workstreams/RECT-H3/2026-12-15/all-equality-and-negative-transfer/CONTACT_SHADOW.md`
- `c8dd8e3d1f0d482fab253bf9bdd0e76808cc32a8` `Friedland/Workstreams/RECT-H3/2026-12-15/non-equality-routing-and-bounded-obstructions/CONTACT_REFINEMENTS.md`
- `c1aa9c7e9b64a4e22d7f35bd60c3a1e7587fad06` `Friedland/Workstreams/RECT-H3/2026-12-15/bounded-gale-closure-and-extended-negative-routing/EXACT_RADIAL_KERNEL.md`
- `fd7805fb108cc89e2f305a539b9433bc32609bde` `Friedland/Workstreams/RECT-H3/2026-12-15/bounded-gale-closure-and-extended-negative-routing/FRACTIONAL_PURE_ARM.md`
- `5d0a8fe4574c7d449a8cd71b9898666892559eee` `Friedland/Workstreams/RECT-H3/2026-12-15/uniform-high-rank-contact/PROOF.md`
- `aea23f39e3ed8129a6999582df92b0e5ab9a6f14` `Friedland/Workstreams/RECT-H3/2026-12-15/uniform-high-rank-contact/LIFTS.md`
- `46367e00b845214e12cdacc27a66c5c109d12627` `Friedland/Workstreams/RECT-H3/2026-12-15/linear-50-and-global-negative-packets/LONG_RADIAL.md`
- `e974bf687bb5b2665cca8918f55d46f9982b9619` `Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-threshold-and-larger-defect-free-band/COMMON_TANGENT.md`
- `7a8b8366559391f85c6d97227312a9c3ba185ef2` `Friedland/Workstreams/RECT-H3/2026-12-15/all-canonical-positive-budgets/PROOF.md`
- `170ace23078f28202171de35db7c8f83bd7fb67d` `Friedland/Workstreams/RECT-H3/2026-12-15/non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md`


- Audit base: 69de3db72b31adf99da4eb240928ed63aaed519e; the current ledger and trace were read there. The proof reuses the effective-strip movement and projection inequalities, ASYMPTOTIC_STRIP and VANISHING_RATIO_STRIP, and POLYNOMIAL_LATTICE in the first-layer-half-square-and-cut-lattices package, fixed 570816ed9a796fb55e4d66cf7c90ddad578c5474. QUADRATIC_TAIL and CUT_GROWTH are fixed at b69b60a379a09050afc4cd992f1230214b95b4d3.
- The external lex-shadow input is [Mermin and Peeva, Theorem 2.18(1)](https://pi.math.cornell.edu/~mermin/papers/Hilbert_functions_and_lex_ideals.pdf#page=8), only in the already pinned normalization of CONTACT_SHADOW. No independence assumptions on moving contact planes were added.
- The effective and asymptotic closures are characteristic-zero mathematical proofs relative to the cited papers. No historical archive-wide independent reproof, external review, Lean or official acceptance.
