# Accepted G29 physical + Padé checkpoint 1160
Archive 20261221T123654Z-checkpoint.tar.gz SHA-256 b12db9fdf335a8dcb6660096ca3e01085626df99350b69a5041a5688e11b98ce. Outer+inner hashes and clean additive restore passed. 13 fresh modules, no 1128 replay. Strict22/K17 under unchanged j1/-M3350 and memory guard. Strict58.575s/K91.174s, guard wait608.313s and hold150.809s separately, peak3307992/2855084 KiB. Interim 4-module archive is a snapshot of the same verification sequence, not four extra checks. Exact source/object/strict/kernel pins in Next1160/ACCEPTANCE.tsv and Next1160/log/.

Next1160/Source/G29C1160Actual.lean, Strict3.992s/K6.533s:
    RectangularH3.Krylov.TemporalCompact01L.first_one_thousand_one_hundred_sixty_actual_joined :
      G29Temporal32At1128_01L.at1160Last = (exactScaled^1160).mulVec actualInitial ∧
        ∀ k<1160, observed1160 k = moments exactScaled actualObserver actualInitial k
Next1160/Source/G29C1160Prefix.lean, Strict3.279s/K6.951s:
    RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix1160_physical
        (k : ℕ) (hk : k < 1160) :
      (digit (2^40) packedmoments k : ZMod 1009) =
        moments exactScaled actualObserver actualInitial k

Both expose only propext, Classical.choice, Quot.sound. First residual still needs 922 observations (29 windows, last26). Last comparable pure-check window149.749s gives about72.4min pure check under a simple conditional extrapolation, excluding variable shared wait, terminal consumers and all other banks. No new determinant, unconditional GridSpan, or official cut; 34/38 blocks unchanged. Final 26 time-lane/first determinant plan and q152 comparison are source-level notes only.

Next1192 generated only (.253s), hash manifest and exact input pins in GENERATED-PINS-1192; start G29C1192Words0 only in authorized next round. No active worker; continuation lock checked idle.
