Rebuild the Upper35 series per assembly13to24, in the stated order.
With those objects and dependencies on LEAN_PATH, run:
 
    export LEAN_NUM_THREADS=1
    while read -r module rest; do
      leanchecker -v "$module" || exit 1
    done < VERIFIED.tsv

These are module-level replays with existing imported environments. They do
not certify imported dependencies not named in VERIFIED.tsv, and are not
Left to Solve acceptance. Existing binaries are not needed to reproduce the
evidence; hashes identify only the specific binaries replayed here.
