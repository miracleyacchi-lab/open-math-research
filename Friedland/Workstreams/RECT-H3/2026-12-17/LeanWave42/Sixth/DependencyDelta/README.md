# Uniform sixth-excess closure: exact type, sources, and rebuild index

Lean 4.33.1 with mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The checked terminal is [src/Early45Terminal.lean](src/Early45Terminal.lean)
in namespace `RectangularH3.AxisGraph.Many`, with implicit `{a b c : ℕ}`:

    strict_through_sixth (H : Strict a b c) (hE : deficit a b c ≤ L a b + 6) :
      GridSpan a b c (expected a b c)
    inclusive_through_sixth (H : Inclusive a b c) (hE : deficit a b c ≤ L a b + 6) :
      GridSpan a b c (expected a b c)
    exact_iff_above_sixth :
      H3Exact ↔ ∀ a b c, Strict a b c → L a b + 6 < deficit a b c →
        GridSpan a b c (expected a b c)

Strict means 4 ≤ a ≤ b < c < (a−1)(b−1). Inclusive replaces ONLY
the last < by ≤, using Boundary.boundary_grid in the equality branch;
that boundary is not a hypothesis or part of the strict official statement.
Here L = a+b−2, expected = ceil(abc/(a+b+c−2)), deficit = ab−expected.
GridSpan takes the three factor arrays in Fin (2abc+1) *before* the
universal complex target, then existential velocities. See the exact
definitions in Coverage and Target. H3Exact remains open above the cutoff
except for separately proved regions; the equivalence does not solve it.

The E = L+6 argument dispatches a = 4; otherwise it uses small checks
(L ≤ 13), a 4×5×7 rank-10 seed with a width-two/price-three component
(L = 14), explicit incidence layouts (L ∈ {15,16,17,23}), and general
geometric constructions for the rest. In particular it does not assume
a fictitious fourteenth palette place at L = 14. Earlier E ≤ L+5
comes from Early39Fifth. The 14 printed axiom sets in Early45Terminal.log
are contained in {propext, Classical.choice, Quot.sound}. This is an ordinary
terminal compiler result against imports, not a fresh independent kernel
check, a full repository rebuild, or official acceptance.

## Frozen input paths

The base is miracleyacchi-lab/open-math-research at
`98bcf2e624747418074a81e8ec6bb9d6e604ff41`, not a moving branch.
This is a delta plus a candidate reconstruction manifest, not a stand-alone
dump of the entire closure. SOURCE_SHA256 lists all 967 flat source hashes
in dependency order. EDGES.tsv is importer then import; EXTERNAL lists 74
external imports. SELECTION.json records the earlier shadowed source names
and identical objects used to resolve three missing adjacent source files.
Source/object pairing alone does not certify build history.

- 581 uncompressed Lean blobs identified by Git object ID and checkout
  path in BASE.tsv. Cross-checked against the base Git tree.
- 182 literal Lean members from five older gzip tar archives. The split
  object IDs were matched to the base tree, and the unpacked member
  hashes to the observed source bytes.
- 174 generated sources: 173 in Friedland/LeanArchive/2026-12-16/Generated/
  (56 split parts) and 1 in Friedland/LeanArchive/2026-12-16/Continuation/Generated/
  (one part). GENERATED.tsv lists original SHA256, exact inventory path and
  member name. Both INVENTORY.json object IDs, all 57 part object IDs,
  and the inventory hashes against the original observed source bytes were
  checked. This inventory match is not a fresh decompression/replay.
- 30 delta files (178,700 bytes) in src, including the terminal and
  previously unlocated dependencies. No previous files are overwritten.

MEMBERS.tsv identifies every packed source. For each logical archive,
concatenate the exact part paths in PARTS.tsv in listed order, checking
the recorded Git blob IDs. The logical archive need not itself be a file
in Git. Extract the indicated regular members as flat module names only.
The following tool performs these checks without running archived code.
Use a full checkout at the pinned revision, including large old parts.

    cd /path/to/this/packet
    sha256sum -c --quiet SHA256SUMS
    packet="$PWD"
    python3 restore.py /path/to/pinned/checkout /new/flat-tree
    cd /new/flat-tree
    sha256sum -c --quiet "$packet/SOURCE_SHA256"

For a clean build expose only the pinned library directories and the new
flat-tree on LEAN_PATH. Use a memory-guarded worker, one module at a time.

    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -M4600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
    done < "$packet/ORDER"

The fresh reconstruction from a full base checkout, library rebuild,
full-graph replay, and official checker remain pending. The new sources,
manifest hashes, direct object pins and acceptance log do not replace those.
