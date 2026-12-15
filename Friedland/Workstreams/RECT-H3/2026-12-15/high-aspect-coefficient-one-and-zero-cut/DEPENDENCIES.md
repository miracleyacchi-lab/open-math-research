# Dependencies and scope

Base reviewed: b9128fd9f6f0fe99875b48dd33e020af8e3344e6; shared LEDGER and PROOF_TRACE pinned there. Official target [H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3), source [Friedland](https://arxiv.org/abs/0805.3777).

Within this December 15 workstream at the base above:
- FRACTIONAL_PURE_ARM in bounded-gale-closure-and-extended-negative-routing (actual pure-arm interpolation); MIXED_HESSIAN in all-c-coverage-and-mixed-hessian (actual mixed test and loss factor); CONTACT_PLANES in contact-planes-and-global-negative-peeling (actual plane test); CONTACT_REFINEMENTS for p=c, s=1 exclusion, and fixed-fiber geometry.
- LONG_RADIAL and WIDE_FREE in linear-50-and-global-negative-packets (symmetric generic old incidence, genuine long lift, prior cubic width); SYMMETRIC_SUBMERSION, CONTACT_CUTS and QUADRATIC_TAIL in local-cuts-and-symmetric-long-axis (generic incidence and actual line-cut prerequisites, previously proved small deficit range).
- all-canonical-positive-budgets/PROOF and earlier equality closure identified in the shared trace (reused, not counted anew).
- omitted-label-and-gale-displacement/FIXED_FIRST, first-layer-half-square-and-cut-lattices/FIRST_LAYER_STRIP, and full-first-layer-and-aggregate-frame-shadow/{AGGREGATE_SHADOW,LOW_JUNCTION} for the wider first layer only. The normalized lex-shadow input is pinned in AGGREGATE_SHADOW dependencies. Fixed-first is **not** used for the higher-layer theorem, where the own-kernel genericity hypotheses would fail.

No official or Lean acceptance and no independent external review.

HIGHER_FRAMES uses the exact radial kernel, long-selection incidence,
and the aggregate-frame lex argument already named above. It proves
a new small-frame dimension lemma by incidence over the real old labels,
not by invoking FIXED_FIRST outside its range.
