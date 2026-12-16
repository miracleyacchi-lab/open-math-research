# Replaying the Lean sources

Use the Lean 4.33.1 toolchain and pinned mathlib from the earlier waves.
The preceding checked FourEven and OddBudget modules and the imports
listed in STATUS.md are required. Add this source/build directory and
those prior build directories to LEAN_PATH and compile in the given
order, using one Lean process at a time:

    lake env lean -j1 -M3072 -DwarningAsError=true --root="$S" \
      -o "$S/$M.olean" "$S/$M.lean"

The build logs record each final axiom check. The symbolic proof does
not use native_decide or enumerate an unbounded set of dimensions.
Check sources and logs with sha256sum -c SHA256SUMS.
