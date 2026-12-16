# Independent compiler-object checks · narrow upper

This supplement covers all 62 Lean modules in the seven packets, including
61 modules on the final import path and one unused historical example.
The field theorem itself is in packet seven, not in this driver.

Run with the seven packet directories in publication order:

    sha256sum -c SHA256SUMS
    python3 validate_packets.py path1 path2 path3 path4 path5 path6 path7 --audit .

The project used Lean 4.33.1 and the Mathlib revision documented in the
seven proof packets. All links to local binary-object digests use the
exact binaries checked; rebuilt digests may depend on paths. The driver
imports no proof source, adds no new axiom, is not used to build the
proof, and calls Lean 4.33.1's own replayFromImports (from LeanChecker).
The only change relative to the CLI is bypassing name-based filesystem
discovery and scheduling: use an explicit list and process each entry in
sequence. After compiling the proofs per the packet instructions, place
their module directories and previous dependencies on LEAN_PATH. For a
one-at-a-time repetition of each check, use:

    tail -n +2 receipts.tsv | cut -f1 | while read -r m; do
      LEAN_NUM_THREADS=1 leanchecker -v "$m" || exit 1
    done

or create a file of module names (one per line), then:

    NARROW_REPLAY_LIST=names.txt lean -j1 -M3500 ReplayNarrow28.lean

The checks here ran in small batches. Peak recorded batch RSS was 3,212,040
KiB. Receipts distinguish command-line replays from direct invocations of
the exact toolchain replay function. Per-module replays check the declarations
of that module against its imported environment. They do not independently
replay all historical imports or Mathlib. The older.tsv list is a source-based
transitive index of 98 older project imports and their resolved SHA values,
not an independent verification receipt. This is not an LTS checker result.
