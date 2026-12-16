# Rectangular H3: the first band at first axes 13–24, second axis at most 64

## Lean result

`RectangularH3.Middle29.Early.first_band39` in [PairWingLight39](Sources/PairWingLight39.lean) constructs the bounded integer `GridSpan a b c (expected a b c)` witness whenever

- 13 ≤ a ≤ 24, a ≤ b ≤ 64,
- b < c < (a−1)(b−1), and
- c ≤ L+4 with L=a+b−2.

No chart, local-rank or residual-list hypothesis remains in this result. The domain has exactly Σ(65−a)(a+2)=11,296 triples (a from 13 through 24). This count describes the domain; it is not the proof. The proof combines the original registry with the 59 individual residual witnesses in [PairWingCells39](Sources/PairWingCells39.lean). Those 59 are included in the total, not added to it. The [terminal compiler audit](Logs/PairWingLight39.log) reports only propext, Classical.choice and Quot.sound.

This is not the unrestricted `PaperInputs.early` field. Neither the larger first axes, larger second axes, nor the entire upper residue follow here. No full transitive replay or official checker result is claimed.

## Restore exact sources

The [index](SOURCE_INDEX.tsv) specifies one file per module, its SHA256, Git blob ID, byte count, origin, and path. Use a source checkout containing the Friedland paths from commit `98bcf2e624747418074a81e8ec6bb9d6e604ff41`. The restore utility never runs archived files. It uses 189 earlier raw sources and 28 earlier compressed sources (all 20 previous archive fragments pinned in PACKED_INPUTS.tsv). The delta provides 14 text files plus 42 certificate sources in three ordered fragments, each at most 384 KiB. Concatenate those in lexical order to reproduce the local archive named in ARCHIVE_SHA256. The utility does this in memory.

From this folder:
```sh
sha256sum --strict -c SHA256SUMS
python3 restore.py /path/to/repository ./clean-sources
(cd clean-sources && sha256sum --strict -c ../Pin/SOURCE_SHA256)
```

[RESTORE.log](RESTORE.log) is from a byte-level reconstruction using a local mirror checked against the fixed Git tree. The historical source/object selection notes are in Pin. For a fresh build set LEAN_PATH for Lean 4.33.1 and a built mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, with no stale project objects on the search path, then:

```sh
cd clean-sources
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r m; do
  lean -j1 -M3650 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done < ../Pin/ORDER
leanchecker -v PairWingLight39
```
The last command checks the terminal declarations against their existing imports, not the imports transitively. LOCAL_RECEIPTS.tsv records the hashes of the original local compiler packet manifests; Pin/INPUT_SHA256 identifies the original terminal receipt. Logs contains the corresponding compiler output and source/output checksum pairs.
