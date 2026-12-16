# W25 Steiner replay

Reference baseline: 1227d0efd8a1a8ce87509def2cefa29814147747. Use the prior compiled packages on LEAN_PATH, Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Hashes of direct project sources are listed in INPUTS.sha256; resolve by module name in the upstream packages.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M6000 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

All modules in ORDER compiled with warnings as errors. The compiler outputs record the printed axioms. Independent leanchecker replay succeeded for: SkolemRows25, SkolemLaw25, SkolemDesign25. No other new or transitive kernel replay is claimed. RSS measurements, where available, count memory-mapped pages and can vary with residency.
