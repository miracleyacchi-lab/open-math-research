# Wave28 · complete smallUpper34

NarrowFinal28.lean proves RectangularH3.SplitBatch27.Narrow.smallUpper34.
Its statement is the literal PaperInputs.smallUpper34 field, not an
implication from a geometric oracle, a search success, or an endpoint table.
This completes one field; no assertion of global H3 or LTS acceptance.

* Depend on the six earlier narrow upper packets in order; the base reviewed
  in Wave28 is cd69133e1512a4adbafcfac56635ecac9f7b588c. The directly
  imported older modules include SplitFin26, SplitLeaf26 and NineSplitRoute25.
* NarrowScalar28 transfers a nonzero scaled right inverse of the genuine
  integer augmented matrix to complex surjectivity. NarrowLeaf28N3 supplies
  exactly one new leaf (3,3,3;0,0,4,5). It checks all 729 entries of
  M times R = 4I using the actual matrix from SplitRaw26. No floating point,
  external rank, trusted search, or native decision is used.
* NarrowRoute28 and NarrowNodes28 give constructor proofs of the
  three final roots using this new leaf. The tactic builds typed proof terms.
  The elimination proof in NarrowFinal28 invokes existing two-child gluing,
  including simultaneous parameter sharing. Theorems grid188, grid231,
  grid235 are literal bounded-grid witnesses at ranks 303, 376, 377.
  The previous exact three-case equivalence completes this field.

## Verification
Run sha256sum -c SHA256SUMS in each directory and python3 unpack.py to
assemble any compressed Lean sources. Check sha256sum -c SOURCE_SHA256.
Using Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and preceding modules on LEAN_PATH, compile each directory in its ORDER:

    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M3500 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
    done < ORDER
    LEAN_NUM_THREADS=1 leanchecker -v NarrowFinal28

The compilation logs include axiom audits. Separate *-kernel.log files apply
only to the modules named there, not a full independent replay of all
transitive imports. Binary digests record original local builds.

For an independent arithmetic census run scope28.py with the seven packet
directories in order. It reads SHA-checked tables or final literal roots
and reproduces scope28.log. These counts are diagnostic. The Lean proof
itself quantifies over the entire field. The original exact 15,783 tops
cover 25,726 triples; the last 3 here cover the last 12.
