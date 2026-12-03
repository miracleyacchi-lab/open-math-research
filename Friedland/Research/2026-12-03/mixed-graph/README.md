# Friedland research checkpoint — mixed receiver graphs

- `THEOREM.md`: exact hypotheses, characteristic-zero proof, weighted strips/internal sources, two perfect bands, limitations.
- `verify.py`: arithmetic, graph components, full star construction.
- `weighted.py`: remove protected-label column bound; internal-cycle normalized quotient tests.
- `cycles.py`: complete internally supplied cycle construction and arithmetic, original Jacobian tests.
- `base.py`: integer modular elimination and original Jacobian builder reused from the earlier MIXED-STAR package.
- `replay.py`: independent elimination/reconstruction of all six saved projected derivative witnesses from the actual factor arrays.
- `*.npz`: integer factor witnesses. `Z0`, `Z1` denote initial/perturbation factors; `Z` denotes a literal successful original Jacobian.
- `MixedGraph.lean`, `check_lean.sh`: nine uncompiled helper candidates, not an official proof or submission.

## Reproduce (Python with numpy, numba and scipy; no network calls in the scripts)

```bash
python verify.py arithmetic
python verify.py local
python verify.py global
python weighted.py
python cycles.py
python replay.py
sha256sum -c SHA256SUMS
```

The independent replay uses the six stored projected witnesses; the literal 8x16x22 Jacobian was checked directly by `cycles.py`, not independently replayed. Two epsilon=1 literal failures are preserved in `cycles.log`.

To try the Lean helper file in MSYS2 UCRT64, first enter an existing installed compatible Mathlib project (e.g. a local project with the already installed dependency/toolchain). Run `bash /path/to/friedland-mixed-graph-20261203/check_lean.sh`. No actual Lean version or pinned official parent is available here; `lake` was absent, exit 127. Do not submit these helpers as an official proof.

All mathematical work and tests in this checkpoint were performed locally, without GitHub communication. Full Friedland proof, arbitrary routing/packing existence and full official Lean formalization remain incomplete. Novelty relative to all literature is unverified.
