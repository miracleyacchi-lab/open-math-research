# Exact combined Wave22 residual

The source imports checked Wave22SteinerResidual and OneTailExact, and their direct-input hashes are in INPUTS.sha256. Use Lean 4.33.1 / mathlib 0df444a360eaa60ab8c11dca51a86af692955474 with both builds and transitive dependency roots on LEAN_PATH. Honor the w22-four replay dependency order. Avoid simultaneous historical replay jobs.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -j1 -M6000 -DwarningAsError=true --root=. -o Wave22CombinedResidual.olean Wave22CombinedResidual.lean
    leanchecker -v Wave22CombinedResidual

This optional next checkpoint leaves the old SmallRefined21 and NarrowSteiner22 unchanged. It uses the true covers_third_gap_grid at Strict dimensions to remove CoversThirdGap from the near and long residual descriptions. The true geometric new coverage is a=4 and c=b+5; with L=a+b−2 it belongs to the near strip, so the long exclusion is redundant. The exact equivalent residual does not resolve its remaining hypotheses.

Compiler, standard-axiom audit and separate leanchecker replay passed.
