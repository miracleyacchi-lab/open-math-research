# Fast, byte-exact standard 12-row zip regeneration

This is an input generator and reproducibility check, not a Lean proof.
A first-available-pivot GF(5) right inverse is verified row by row using
integer dot products and directly serialized as transposed digit trees.
No temporary untransposed Lean files, manually trusted matrices, recursion
through a Python Lean parser, or rank assertions enter the verifier.

The main group (12,89,95) includes the exact source hashes of all 87
candidate literal modules and the layout; the two other groups include
the first 13 candidate modules each plus their layouts as serializer
controls. The direct-replay32.log reports ordinary byte comparisons to
the original prospective Lean inputs, **not** Lean compilation results.
For actual proof status and axioms, consult the separate checked receipts.
The files can be generated one at a time.

## Replay in a clean directory

Use C++17, Python 3 and NumPy. The source hashes are portable; timings
are machine-specific. The set of positions is explicit. The algorithms
also allow later positions for the two control groups via command line.

    sha256sum -c SHA256SUMS
    c++ -std=c++17 -O3 fast_inverse.cpp -o fast_inverse
    export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
    python3 direct32.py 12-89-95 out $(seq 0 86)
    python3 direct32.py 12-120-124 out $(seq 0 12)
    python3 direct32.py 12-139-141 out $(seq 0 12)
    (cd out && sha256sum -c ../SOURCE_SHA256)

Use explicit positions as above. Alternatively, with a companion compact
receipt's ORDER and SOURCE_SHA256 in this directory (single group only),
a call without the position arguments checks that receipt's roster.

No finite test here is a substitute for a terminal GridSpan proof.

## Ordinary Lean checkpoint (distinct from generator replay)

CHECKED_ORDER lists the layout and **56 of 87** checked
literal modules for (12,89,95). The corresponding source and local
object hashes are bound separately. 52 pre-existing proof
receipts and the layout receipt are in the companion
short-zip89-index32-52 whose exact manifest is in BASE_SHA256.
Only the 4 new receipts are duplicated here in logs/. Use
INPUT_SHA256 for the three imports; OrbitRadix80Zip31 is not needed
for these checked 12-row, width-89 literals. No GridSpan proof or
change to the exact finite roster follows from this incomplete subset.

To repeat the ordinary Lean part after regeneration, use Lean 4.33.1 and
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, with built imports and
the output directory on LEAN_PATH:

    cd out
    sha256sum -c ../CHECKED_SOURCE_SHA256
    while read -r m; do lean -j1 -M1800 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ../CHECKED_ORDER

This is a local compilation receipt, not independent project-kernel replay
or official acceptance. Object hashes are build-specific.
