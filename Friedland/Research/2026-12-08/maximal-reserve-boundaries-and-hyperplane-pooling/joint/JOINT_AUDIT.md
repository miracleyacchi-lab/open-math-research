# Hyperplane pooling verification and scope audit

2026-12-08 JST. Starting repository main
`b595734ad19fa1f9a2a4811d6fc5111cd3d101fe`.

## Dependencies actually read

The five unchanged research source copies and the separate unchanged original
literal-equation engine are listed with original Git blob and
SHA256 hashes in `SOURCE_MANIFEST.json`. The marked-only theorem is independently
proved by projected rank-one pair constraints; it does not require the earlier
F062 Cauchy batching proof. Free-column pooling depends on the actual
evaluation-plane dominance lemma in joint-column-rounding. The proof has been
cross-discussed with the independent literature/audit agent, including the
dominance/preimage issue. Its completed independent review is
`../audit/HYPERPLANE_ENDPOINT_REVIEW.md`, SHA256
`5ad896b37980b21ca79dfd79a4ff0358b93e6f0e1d470b1e7734922ffc1cf5b0`,
against main proof SHA256
`09e6790694583dfaec97c95b914a1a5c9c0410d0a53631c275419abde8b575c0`.
The F062 and proportional-scaling files are used for scope comparison.
MIXED_NEXT pins the unresolved original square target.

The following additional fixed repository proofs were read, without copying or
claiming independent reproof of their whole histories: exact-pair-rectangular,
two-slice-mixed-exact, exact-high-density-mixed, even-square-mixed-tail,
quadruple-satellite-merging, dual-jet-matroid, mixed-subset-slice-degree,
gale-prefix-mixed-degrees, and local-gale-congruence. In particular, the prior
rank-one jet matroid criteria are not presented as new results here.

## Executed exact verification

Command:

```
OPENBLAS_NUM_THREADS=1 python -u continuation/joint/verify_hyperplane_pooling.py > continuation/joint/verify_hyperplane_pooling.log
```

All completed:

- 46 actual-factor systems over GF1009/GF1013;
- 650 reduced prefix ranks, including initial rank zero and every probe prefix;
- 10 independent literal original derivative systems, 100 full-matrix prefix
  ranks, using three-index tensor directions rather than the reduced equations;
- one failed finite-field specialization retained with its reason and seed;
- 500 exact integer controls of the rectangular family, odd d from 5 through
  1003.

The reduced code reconstructs actual normal spaces from actual radial pairs and
full tangent constraints. It verifies their common-vector evaluation maps have
rank d-1 and annihilate their respective actual first factors. Free probes are
actual B-basis vectors on individual free C-columns; the final probes share one
actual B-vector and a Vandermonde list of C-coefficients. The literal checker
independently generates A-, B-, and C-derivative vectors for each original point
and A-only vectors for each external arm. No predicted Schur matrix is provided
to that checker.

The finite tests support implementation and formula checks. The infinite
quantifiers follow from the symbolic proofs and the pinned dominance theorem.
No local Lean kernel, full original square certificate, literature novelty,
or exhaustive prior archive claim is made.

The supplementary `FIXED_PAIR_DOMINANCE_OBSTRUCTION.md` proves a parameter
dimension obstruction to full Grassmann dominance with the common long pairs
fixed. It applies to every even m>=70 at a=9 and does not imply a tensor
defect. `check_fixed_pair_obstruction.py` completed 1000 exact integer width
controls; its JSON records all values. The proof depends on the pinned
quadruple-satellite local formulas and promotion result, and the fifth source
copy pins that dependency.

## Main scope limitation

The original square reduction generally uses dependent marked C-factors t>c.
The present theorem assumes t<=c, and explicitly retains that limitation.
Its unbounded perfect rectangular family is a consequence and is not a claim
that these formats were previously unknown. The original assigned parent
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2` remains OPEN.

## Independent continuation review

The subsequently requested all-odd boundary detector review and eight
complementary pure-C original-equation controls are preserved separately in
`boundary_literal/INDEPENDENT_BOUNDARY_REVIEW.md`. They do not change the
hyperplane theorem, its dependency set, or its finite-system counts above.
The boundary controls passed without retries, and retain the original radial
and mixed equations with a gamma-by-rho residual-shape assertion.
