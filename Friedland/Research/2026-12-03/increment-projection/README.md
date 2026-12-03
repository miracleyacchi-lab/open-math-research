# Friedland: increment projection / last-four bridge

Read `THEOREM.md` for the complete mathematical argument and limits. The core results are: (i) the projection dimension budget for arbitrary trilinear linear systems and a rank-one-flattening obstruction to equality, (ii) no rank-one flattening at expected rank minus one in the whole ordered critical interior a≥4, (iii) the last-four bridge and strengthened remaining-rank bound. The stationary-increment property is known and attributed to Blomenhofer–Casarotti. Full conjecture remains open in this work.

Replay exact rank witnesses without regenerating them:

    python verify.py replay

Other computations:

    python verify.py curves extremal arithmetic
    python verify.py bridge

Requires Python, NumPy, Numba. `bridge` regenerates the coefficient archive; use `replay` to audit the supplied fixed archive. The logs record the executed runs. Finite-field rank witnesses only give complex rank lower bounds; the general proofs are over C.

`IncrementProjection.lean` is an uncompiled supplemental arithmetic candidate, not a formalization of the whole result. With an existing local Mathlib project as current directory, invoke the package's `check_lean.sh` by its path. It never tries to acquire dependencies or access GitHub. `lean.log` records the local unavailable-toolchain result. No official proof/PR/Lean acceptance is claimed.
