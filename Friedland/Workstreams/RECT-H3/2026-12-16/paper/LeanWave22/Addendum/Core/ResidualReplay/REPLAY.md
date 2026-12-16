# Exact expanded binary-Steiner residual

Wave22SteinerResidual imports the checked Wave21SmallRefined and BinaryExpandedGate22 modules; their source checksums are in INPUTS.sha256. Use Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474; place the previously built dependency files and the transitive import paths on LEAN_PATH. This final import includes the historical modules; run with a single Lean process and avoid overlapping it with large historical checker jobs.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -j1 -M6000 -DwarningAsError=true --root=. -o Wave22SteinerResidual.olean Wave22SteinerResidual.lean
    leanchecker -v Wave22SteinerResidual

The exact reductions narrow_steiner_iff, near_steiner_iff and long_steiner_iff add only the exclusion of ExpandedBinaryCertified, using expanded_binary_certified_grid in the removed branch. The combined theorem official_target_iff_steiner22 keeps Wave 21's small residual unchanged; with_steiner22 may accept a separately updated small branch. These are exact equivalent residual descriptions, not proofs of the open residual obligations or official checker acceptance. The standalone 13-head theorem and any new finite keys are separate increments and not inserted silently.

The compiler, printed standard-axiom audit, and separate leanchecker replay all passed.
