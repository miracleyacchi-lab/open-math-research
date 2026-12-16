# Odd-tail and heterogeneous actual tangent matrices

This six-module packet is an extension of the checked Wave 20 square and rectangular pencil packets, not a replacement for them. The Wave 21 base is bd0bc046… . Wave20 rectangular-input SHA256SUMS digest: 20de9cf437ad447522947785a5e568f3f1b6d869477f15ef3e924304f39a4e87. Wave20 square-input SHA256SUMS digest: 7e680ef008cb05e49091a44bcd9b1c1310c4d3ae0a00c7b37c4755b242f799ec. The unchanged direct-input Lean files are pinned individually in INPUTS.sha256. Put their build outputs and transitive dependencies on LEAN_PATH, and use Lean 4.33.1 with mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

Each of these six files passed Lean, the printed standard-axiom audit and independent leanchecker replay. None of these checks is an official checker submission or a fresh independent replay of all old project dependencies. There are no external certificates or finite tangent-rank experiments in the proof.

The exact main theorem is RectangularH3.ShortPencil.Hetero.grid_odd_tail. Under 3≤t≤a≤b, s≤a, n*t+s≤r, 2*(a*b)≤2*r+t*L a b, and (a−s)*(b−s)≤r−s, it returns GridSpan a b (2*n+1) r. The result is the literal bounded-grid witness with factors chosen before the target, not just a conditional rank paraphrase. Odd and even t both covered. There is no n>0 or Strict premise on this sufficient theorem.

PencilOddFamily.odd_family proves the exact expected-rank theorem for (7,6*k+7,22*k+21), every natural k. These formats are strict, above L+4 and outside all three even-axis pencil orientations (all dimensions are odd). This is a specialization, not a separate general proof.
