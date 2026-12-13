# Focused diagnostics, 2026-12-13

Evidence: https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49118735622/job/151094915858
Exact tested commit: 4e82704a33b03ad4fbf44c8513aefa521859815c.
Preflight succeeded (3222 active modules, no added imports; input hash c37530de27fe6d4b20e9f3142f4007126be21ff3be98e4578ceea3ec6659dc57).
Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Both focused builds failed (not OOM or timeout). No independent replay or successful full-file axiom audit. The compiler's temporary sorryAx on errored declarations is NOT evidence of verification.

- FourierMinor line 68: the positive branch simplifies the quantified predicate to forall j, True, leaving the conditional coefficient equality unsolved; line 69 also warns unused true_and. Replace simp only [hs, true_and] with simp [hs]. No statement changed.
- FourierUncrossing line 37: add_lt_add_left in this pinned library returns q + k < q' + k, whereas the goal is k + q < k + q'. Replace this tactic with linarith only [hqq] after rw [hs]. No statement changed.

No root import, dependency pin, verifier, scope or allowlist change. Only these two diagnostic-driven local proof fixes. Retain the same two-module focused scope. Corrected source is not verified until the new exact-input run passes build, replay and audit. No official proof submitted.

## Original source audit carried forward
Direct manuscripts read in full in this iteration (not independent verification of all proofs or their transitive dependencies):
- 2c864453cf1c21eb6a62743121b5834ac26ce89e — canonical §§0–6; ExactTarget / PaperAssembly; full unconditional endpoint still open.
- cdf0c916c12772c4d259d2aad4864ec9f3d29635 §§2–3 — FourierUncrossing / FourierMinor; cyclic swap/order drafts not yet active; Hall and orbit Fourier change still needed.
- 206ad431a75f4703acdeecdc1884b18822918bd3 — CastlingIdentity / GenericRankOpen; generic polynomial evaluation transfer and free rank integration remain.
- f12284686f07989da9e57bb7c3d0bb9f8e0d3c00 — DirectCapacity / BinaryDetector / DenseSupportWitness; outside-strip residual gate not closed.
- b96e7b69a4cd3aff6fc34dae67c5b17dea5b2ab0 — actual two-pole and selected-label prescription, quartic right realization and shared diagonal; joint prescription and secondary rank not fully integrated.
- b2e8c89068627f75458d57a1ae0e8d33caf1e936 — LaurentProjection / RationalPoleProjection / PoleQuartic / weighted charts; actual shared-factor assembly remains.
- df3d743234ea802e2f6196d9eca20a55d73ee14b — extra-label Cauchy and dense allocation; outside gate integration remains.
- 65f284abd76fcba91df587e9092842132df31bc4 — LoewnerNormal / ActualNormalProjection / SupportedGluing.
- c8501590fc9141b0284fc1a4922fe5e88107041e — AdjacentPlane / AdjacentCross / AdjacentSeeds / SharedColumnGluing / AdjacentWidth.
- 1e8b6210f2b39bc084ecbb5bd004b6b9ea110328 — adjacent parity/receiver arguments; do not replace existing adjacent construction.

Next original paragraph: cdf0 §2 cyclic swap/order after these two independent modules pass. For §3, retain original Hall density argument: if g=gcd(A,u) and m*u>=A-g, write ell*u=A*q+r. The remainder is divisible by g. If r=0 the extended interval lower bound is >=q; otherwise r>=g gives >=q+1. Thus floor((ell+m)*u/A)>=ceil(ell*u/A). For u/A>=C/B the latter is >=ceil(ell*C/B). Balanced indicators telescope. Need cyclic component decomposition and Hall application (Mathlib finite Hall), then Fourier orbit basis changes. This is an audit of the original arithmetic, not a new sufficient condition.

Dependency direction: grid/ExactTarget <- common supported gluing <- outside/narrow full local witness <- shared diagonal + finite deformation <- real joint repair <- structured secondary rank <- Fourier/Castling <- finite matching / Hall. Conditional endpoint not final.
