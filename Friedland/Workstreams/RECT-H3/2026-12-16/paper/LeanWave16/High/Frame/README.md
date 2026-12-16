# Balanced support trace for the mixed exit

MIXED_GROWTH §1 at b505b83240697dd4a9fd9153709471ad18f56122,
FORTYEIGHT §3 at 58927f725f961e631b70391e5c009c50cb93fe14.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Compile in order FortyEightProjection, FortyEightTrace, FortyEightTightFrame,
FortyEightTightExit, with FortyEightOwnerExit (checked16) and verified
ancestors on LEAN_PATH. Flags: -j1 -M3000 -DwarningAsError=true.
Named axiom audits are attached; independent kernel replay is separate.

M. For a matrix A with N rows, ρ columns, unit rows and
(ρ/N) Aᴴ A = 1, the code im A has dimension ρ. If N,ρ > 0 and
W ≤ im A, then N·dim(W)/ρ ≤ |support(W)|. The proof constructs the
Hermitian projector of each subspace using an invertible Gram matrix,
proves diagonal monotonicity by positivity of the complementary
projection, and evaluates its trace on the actual support. No
full-spark assumption is used at the balanced limit.

M, conditional integration. tight_mixed_data now builds MixedData from
unit tight frame equations, OutsideEvaluation and the column-rank budget;
the all-subcode support bound is not an extra hypothesis. This discharges
one of the three geometric inputs to the owner mixed-exit implication
after balancing, not the existence of that balancing.

O. Defect incidence to balanced frame, uniform outside evaluation (8),
column-rank budget, interval comparisons and other exits remain outside
this module. Not unconditional largeFirst or H3.
