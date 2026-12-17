# Stationary Fourier: narrow imports, same proofs

The original demonstration of the failure used
FourierPositiveDispatch131.lean with the same Lean -j1 -M3350 flags:
exit -6 (Lean's interpreter memory exception), peak RSS 3,642,696 KiB.

Two transitive modules imported the entire Mathlib.Tactic index. Both
are cycle/word arithmetic files and use only specific tactics. Their
staged replacements change only import lines:

* FourierCycleZero129: Mathlib.Tactic → Mathlib.Tactic.NormNum.
* FourierFloorWords129: replace Mathlib.Tactic by Ring and ByContra,
  and explicitly import the Finset big-operator API.

The proofs, statements, and proof-packet module names are unchanged.
These are isolated copies, not changes to any original verified source.
The two diffs and checked source hashes make this exact.

| Test | Strict elaboration | Independent kernel replay |
| ---- | ---- | ---- |
| FourierCycleZero129 | PASS, 2.110 s, 1,728,600 KiB | PASS, 3.825 s, 1,471,676 KiB |
| FourierFloorWords129 | PASS, 2.670 s, 1,756,700 KiB | PASS, 3.800 s, 1,490,432 KiB |
| unchanged FourierPositiveDispatch131 | PASS, 3.145 s, 3,189,800 KiB | PASS, 4.680 s, 2,787,288 KiB |
| unchanged FourierStationaryClose131 (parent's endpoint) | PASS, 3.591 s, 3,199,200 KiB | PASS, 5.075 s, 2,790,820 KiB |

No memory cap was increased. The complete stationary-Fourier coded-arm
endpoint is narrower than the full rectangular H3 theorem. Its source
and final replay are in the parent's packet. No claim of H3 completion
or official acceptance is made here.

Suggested replay:

    bash reproduce-imports.sh
    bash run.sh FourierCycleZero129 FourierFloorWords129 FourierPositiveDispatch131

The exact full endpoint is verified in the parent packet with this
directory first in LEAN_PATH and the actual short-batch dependency paths
enabled. The optional replay-dependencies.sh runs independent kernel
replay of old compiled objects transitively affected by this narrowed
graph; it does not re-elaborate their verified sources.
