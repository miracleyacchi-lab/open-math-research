# Unit25 dependency erratum and minimal replay bridge

This directory **supersedes only the source dependency inventory** in
`frozenEchoUnit41` (original SHA256 of SHA256SUMS:
`9162cdf4ed733a84761c4ba04b5eb37880329781a51eb3911b48e2e1a72029ee`).
Keep the original packet intact. Neither of the two A25 tickets nor the
`unit25` source, proof, accepted object, statements, import order, direct
dependencies, or compiler transcripts changed.

The original scanner looked for the first source on the search path
without looking for the first compiled module. The two Wave6 sources
below precede Wave7 but have no corresponding Wave6 object on that
path. For both imports the first object is the Wave7 object, whose
adjacent source matches the Wave7 Git blob. The change concerns
reconstructing the accepted build, not weakening a Lean hypothesis.

| Module | Incorrect Wave6 source SHA256 | Wave7 source SHA256 |
|---|---|---|
| PacketBinMoments | 98c740188920ece8b5aeec63b1593a5f13b40bd4d3ca3fb662b8594413007c55 | 92afe3aa42bcd86990825200af3323f0f433093b56bb66c93e8192aa4b1cd0c0 |
| PacketBinExtract | 2f2fdec33670bf1b3ba899211a4fab881e9fb6aa867990b86e74703e04634d08 | c5063cef9e6b44c7c09cead41bda418cf4d0d570e85ff92d13ebfc4f8e6dda08 |

Wave7 fixes two rewrite steps in `build_moments` and requires
`k.val+u ≤ a.val` (not `≤ a.val+1`) in `Markers.read_low`.
The old source list is unsuitable for a clean build. The corrected
`LOCAL_CLOSURE.sha256` and `LOCAL_DAG.json` differ from the originals
only at those two source hashes. The same 263 local modules and 47
external imports occur in both versions. All 257 modules shared with
WideFleet40 agree on **both** source and compiled-object SHA256.

## What was verified

* The local import-path audit anchored each source at its selected
  object (physical or logical sibling, or a byte-identical duplicate
  object beside the source). OBJECTS.tsv is an observation of the
  local cache, not an assertion of reproducible object bytes across
  toolchains. For Plateau the object copy was matched by bytes; for
  SplitRaw26 the source agrees with its compile receipt despite the
  timestamp discrepancy. An object's hash alone does not prove the
  source/object relationship; a clean rebuild remains the definitive
  check. No cache was moved, rewritten, linked or regenerated.
* The corrective packet includes the two previously compiled bridge
  sources and compile transcripts, copied unchanged from
  `frozenEchoTiny40`. The other dependencies are identified by exact
  Git path and blob ID, or by the minimal WideFleet40 supplement.
* `readback.log` records the round trip to a clean source directory.
  This is a source and import-order check, not an independent kernel
  replay. No H3 closure, new rank result or official acceptance follows
  from this erratum.

## Restoring the exact sources

From here, supply a **complete** Git clone containing PIN (or its
plain exported tree), the companion `replay41-fleet/supplement.zip`
and the unchanged original `frozenEchoUnit41` directory:

    sha256sum -c SHA256SUMS
    python3 restore_unit41.py TREE SUPPLEMENT_ZIP ORIGINAL_UNIT NEW_FLAT_DIR
    (cd NEW_FLAT_DIR && sha256sum -c /absolute/path/to/this/LOCAL_CLOSURE.sha256)

The optional last argument must not exist. Omitting it verifies all
sources without writing files. The restorer does not run Lean or
retrieve missing Git objects. Use a fresh source directory, Lean
4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474, with the
directory first on LEAN_PATH and no stale project caches. Process
ORDER serially with the project resource guard, `lean -j1
-DwarningAsError=true --root=. -o "$M.olean" "$M.lean"`, then
`leanchecker -v "$M"` for each selected module. Checker replay against
imports is not an independent clean rebuild of those imports.
