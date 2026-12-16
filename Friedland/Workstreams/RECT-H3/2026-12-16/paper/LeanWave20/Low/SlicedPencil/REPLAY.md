# Odd-owner pencil: verified square-width packet

These are the checked replacements for **all four** Wave 19 drafts, not additional imports of those drafts. Use the unchanged Wave 19 verified PencilHeadCuts only, and the existing ContactOpen, PacketTarget and Plateau modules; their direct source hashes are in INPUTS.sha256. Do not shadow these updated files with the Wave 19 draft directory. Use Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The commands below expect LEAN_PATH to contain the built dependencies, including their transitive imports. Use an empty output directory or copy only verified Lean sources and receipts, preserving module basenames.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M4100 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

Direct single-process compilation, printed axiom audits and independent leanchecker replay of each of these four modules succeeded. The recorded axioms are propext, Classical.choice and Quot.sound. The compiler logs and the separate replay logs are beside the corresponding sources. No prior external dependency is claimed independently rechecked in this packet. No numerical search is used.

- Local: all_cells recovers both coordinates in each cell from explicit owner arms and outside products. Reuses the verified PencilHeadCuts definitions, rather than redeclaring them.
- Rank: slice realizes these products by actual labels outside the given owner's image. Each local polynomial matrix is surjective at a specialization.
- Global: grid obtains shared first/second factors for all planes by Contact.simultaneous_surjective. It realizes every column by one of the actual three arms, then invokes grid_of_complex. No rank premise remains.
- Family: grid_square proves GridSpan a a (2*n) r if 3≤t≤a, t odd, n*t≤r and a*a≤r+t*(a−1). first_13_14 proves the unconditioned GridSpan 13 13 14 (expected 13 13 14), at 63 labels. perfect_short proves Strict, c<L and the exact GridSpan for (15k,15k,20k+2), k positive odd. These are distinct specializations of one theorem, not separate general proofs.

This is not unconditional all-parameter H3 or an official submission. It does not settle the uncovered unequal widths, arbitrary odd third axes, or the other residual branches of the main proof.
