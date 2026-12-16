# GridSpan 12×120×124 (703) and 12×139×141 (811)

All 29 local project sources in the selected import closure are present
in this flat directory. The order is topological, with direct edges in
EDGES.tsv. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474;
the external library imports are named in EXTERNAL. Use a clean temporary
copy of this directory in the matching Lean/Mathlib environment. With
that environment on PATH and its libraries on LEAN_PATH, run:

    set -eu
    sha256sum --check SHA256SUMS
    sha256sum --check SOURCE_SHA256
    for f in logs/*.ok; do sha256sum --check "$f"; done
    python3 -B recheck-marked39.py > parsed.json
    cmp parsed.json pair-index39.json
    export LEAN_PATH="$PWD:${LEAN_PATH:-}"
    while read -r m; do
      lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean"
    done < ORDER
    while read -r m; do leanchecker -v "$m"; done < ORDER

The recorded local receipts are for the eight new Pair* components,
using pre-existing earlier compiled imports. The last two loops describe
a clean replay, not a claim it has been done for all 29 from scratch.
No external data file or rank oracle is needed by the Lean proofs.
The parser checks only the ordinary leaf derivations. See PAIR_PROOF39.md
for the separate geometric argument; its terminal transfer to GridSpan
is the final checked module PairGrids39. This is not a global H3 proof.
