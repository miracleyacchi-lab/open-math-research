# Short-axis matching, first-width elimination, and exact propagation

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Use the verified import closure through 644d8c09da6d823ca7cdb823c8e56fe7baea3c4a. In particular use MatchingCovers, CriticalLiftG59, ShortSeedDispatch, Wave14FamilyRoutes. Do not replace those checked inputs. Build the modules in ORDER with the project import path plus the output directory on LEAN_PATH:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o NAME.olean NAME.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v NAME

M/Lean: Let 0<u<a−2, J=a+u−2, D=a−u−2. If a=2t+h, hb=tJ, hD≤4, b≥a≥4, the literal grid conclusion holds for every format (a,b+2k,b+2k+u), k≥0. At width b the matching proof uses t marks per slice and exactly the critical label count. The constant-slope identity guarantees no rank jump on the parity ray. The explicit consequences cover every odd a≥13 and the four top strict layers 1≤D≤4 on the ray starting at ((a−1)/2)J, every even a≥14 at D=2 on the ray starting at (a/2−1)(a−3), and further first layers in the indicated two congruence classes. No other parity or smaller width is inferred.

M/Lean: ShortPerfect.reduced_above n removes the three permuted matching gates and six zero-excess sliced orientations from the unrestricted short first-representative obligation at every a>n. A matched earlier point with the same shifted critical offset would be the very same width, by firstTick minimality. The resulting FilteredAbove n is a residual proposition, not a proof of it. For an arbitrary known matching at short width b the exact interval extending it has linear test excess + k·cut < width; the auxiliary theorem plateau_iff is an equivalence, not a numerical scan.

C: Per-module compile and axiom logs and checker replay against the verified imports. This does not certify the upstream import closure afresh or constitute an official submission.

O: Nonmatching initial representatives, remaining general short cases, and the full H3 theorem.
