# Minimal replay supplement for WideFleet40

This source map accompanies the separate compiled41-fleet terminal.
No cache files, regenerated certificates or draft modules are included.

- PIN: research commit 4a2cf985ce59426c5be95e148b25e22ade475eb6.
- PATHS.tsv: 213 dependency sources already in that Git tree, 66 exact
  dependency sources not present there as standalone matching Git blobs,
  and one terminal. Each Git blob ID was computed from the actual local
  bytes; repository entries were matched against the fixed tree by ID,
  not merely by module name. In particular use the corrected Wave7
  PacketBinExtract and PacketBinMoments, not older drafts.
- supplement.zip: only the 66 outstanding sources, unmodified.
- ORDER: dependency-first list. The terminal packet contains the full
  project source SHA256 and import map (PROJECT_CLOSURE.tsv); its own
  terminal and map hashes are bound here by TERMINAL.sha256.
- readback.log records a local round trip: project files corresponding
  to the pinned Git IDs were staged at the matching paths, then the
  supplement and terminal were restored to a temporary flat directory
  and all 280 SHA256 values checked. This was not a network checkout
  or a 280-module clean compilation.

From this directory, with a matching research checkout and the terminal
packet available, run:

    sha256sum -c SHA256SUMS
    python3 restore.py /path/to/pinned/tree /path/to/compiled41-fleet /new/flat/directory

Omit the last argument for a read-only check. The script makes no
network requests and does not invoke Lean. It refuses to overwrite an
existing output directory. The only external imports are the pinned
Lean/Mathlib project packages; ensure Lean 4.33.1 and the matching
project environment are installed. For a clean source replay, put
the new directory first on LEAN_PATH and process the names M from ORDER
one at a time there under the usual memory/CPU guard, using

    lean -j1 -M4600 -DwarningAsError=true --root=. -o "$M.olean" "$M.lean"

The terminal digest here is for the accepted local compiler run, not
a claim of independent clean-build replay or official acceptance.
