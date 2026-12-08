# Friedland continuation: full paired detectors and reliable Lean publication

2026-12-08 JST. The assigned parent is
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.
The parent remains open. This continuation supplies a new uniform paper
theorem, a rigorously scoped Lean lemma, a historical/literature audit, and
repairs to the research verification process.

## Result and validation level

For every odd `a>=257`, the full actual nu3 detector works for every
positive `gamma=a mod 4` with `9 gamma<=5a-128`. The previous low-surplus
theorem is retained; the new incidence argument closes the higher-surplus
range, including interpolation overflow and genuine stripe corrections.
The proof uses the original shared factor variables throughout.

Combining this theorem with the previous nu1 detector gives the exact
critical point count `ceil(am^2/(a+2m-2))` for both parities of `m` once

    m >= T(a) = max(M1(G1), M3(G3)) = (9/10)a^2 + O(a).

All exact formulas and every ceiling carry are proved in
[EXACT_BOTH_PARITY_TAIL.md](EXACT_BOTH_PARITY_TAIL.md). A simpler sufficient
condition is `m>=ceil(9a^2/10+1271a/50+982)`. The old coverage remains in
force: use the union of all proved ranges, or the minimum of old and new
both-parity thresholds. The new threshold is not better for every small
axis, as the example `a=257` demonstrates.

The geometric theorem and tail deduction have completed independent
paper review. They have **not** been formalized in Lean. The genuinely
formalized new component is the sparse-polynomial norm argument in
`ResearchVerification/Friedland/SparseRootNorm.lean`: five theorems on
nonvanishing, evaluation, degree, and root counts over an arbitrary field.
See [LEAN_SCOPE.md](LEAN_SCOPE.md) for exact commands and evidence.

## What changed mathematically

At roots of `Q_a(t)=t^a+t-1`, with `2L=a+1`, one has
`t^(2L)=t(1-t)`. Exceptional minors of the actual paired receiver have
the form `t^L A(t)+B(t)`. Their zeros are zeros of
`B(t)^2-t(1-t)A(t)^2`, a nonzero polynomial of bounded degree. This
replaces an apparent loss proportional to `a` by a constant loss.
The complete argument also handles the radial-contained rank strata,
rank-zero candidates, source reconstruction, the common mixed tuple,
four-slice padding and both actual stripe corrections.

The previously saved paired construction already had a numerically
larger homogeneous/monomial cap. The advance here is full universal
detection inside that range. It is not a numerical cap improvement
over a previously proved full theorem. See
[HISTORY_AND_SCOPE.md](HISTORY_AND_SCOPE.md).

## Reading order and reproducibility

| File | Role |
|---|---|
| [HISTORY_AND_SCOPE.md](HISTORY_AND_SCOPE.md) | Archive inventory, prior results, overlap, exact old/new comparison |
| [LITERATURE_AUDIT.md](LITERATURE_AUDIT.md) | Primary sources, public formal work, exact applicability limits |
| [nu3/FULL_PAIRED_NU3_CAP.md](nu3/FULL_PAIRED_NU3_CAP.md) | Complete new actual-factor geometric proof |
| [INDEPENDENT_MATHEMATICAL_AUDIT.md](INDEPENDENT_MATHEMATICAL_AUDIT.md) | Independent dependency, rank-stratum and tail review |
| [EXACT_BOTH_PARITY_TAIL.md](EXACT_BOTH_PARITY_TAIL.md) | Exact critical arithmetic and original finite-grid quantifiers |
| [LEAN_SCOPE.md](LEAN_SCOPE.md) | Formal theorem statements and verification boundaries |
| [OPEN_TASKS.md](OPEN_TASKS.md) | Remaining mathematical and formal work |

From the repository root:

```bash
python3 Friedland/Research/2026-12-08/ci-stability-and-universal-detectors/verify_bundle.py
python3 Friedland/Research/2026-12-08/ci-stability-and-universal-detectors/check_both_parity_tail.py
python3 Friedland/Research/2026-12-08/ci-stability-and-universal-detectors/nu3/verify_full_cap.py
OPENBLAS_NUM_THREADS=1 python3 Friedland/Research/2026-12-08/ci-stability-and-universal-detectors/nu3/literal_stripe_controls.py
python3 Friedland/Research/2026-12-08/ci-stability-and-universal-detectors/verify_lean_module.py
```

The first two commands use the Python standard library; the two nu3
controls require NumPy/SymPy as imported by their sources. The final
command requires the pinned Lean/Lake environment and downloaded
dependencies. Arithmetic checks and finite-field minors are controls,
not substitutes for the uniform geometric proof.

## CI repair

All 29 failed runs in the inspected 100-run window were classified from
their job logs: 20 incomplete root-import publications, six strict-warning
failures, and three proof/tactic failures. No cache, download or toolchain
failure was identified in those failed logs. Proof corrections already
present in the baseline are preserved.

The shared preflight checks all active imports and pins, can synchronize
missing imports locally, and has six regression checks. The publication
rule requires one atomic commit for a module and its root import. A
running main check now finishes before the newest pending main check;
obsolete PR runs can still be cancelled. Build warnings remain errors,
and both kernel replay and the three-axiom audit remain enabled.

See the repository's [VERIFICATION.md](../../../../VERIFICATION.md) and
[failure audit](../../../../Verification/2026-12-08/lean-ci-failure-audit.json).
Successful research CI covers only the active modules at the recorded
inputs; it is not an archive-wide proof or official Left to Solve acceptance.
