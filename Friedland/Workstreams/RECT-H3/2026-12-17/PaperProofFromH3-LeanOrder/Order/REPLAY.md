# Replaying only the new adapter

Use the same Lean toolchain and already built imports as the pinned Literal107 archive; add the directory with `Literal107.olean` and the directories of its pinned imported modules and Mathlib to LEAN_PATH. Do not substitute a different same-named module. Build in a writable scratch working directory. Reproduce locally, not in an official submission workflow:

```sh
lean -j1 -M3350 -DwarningAsError=true -o PaperOrder126.olean PaperOrder126.lean
leanchecker -v PaperOrder126
python3 check.py /path/to/open-math-research
```

This replay checks the incremental file against archived inputs: it does not rebuild the entire historical closure or the official checker. The tested file introduces no new proof of any cell. The three declarations report only the standard axioms propext, Classical.choice, and Quot.sound. See PaperOrder126.stats for measured resources.
