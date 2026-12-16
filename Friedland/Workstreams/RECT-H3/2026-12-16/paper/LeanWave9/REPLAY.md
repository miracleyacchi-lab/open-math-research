# Replay

Use the same Lean 4.33.1 / Mathlib pin as LeanWave8. Add the prior
lean directories to LEAN_PATH. Build new modules one at a time with
`lake env lean -M3072 -j1 -DwarningAsError=true -o Module.olean Module.lean`.
The checked imports at the tops of the files and the individual `REPLAY.md`
and `modules.txt` lists are topological build guides.

The width-nine capsule generates the exact verified chunks with
`python3 materialize.py`. Its own `SHA256SUMS` also covers the resulting
files. Build the generated files in `modules.txt` order, then
`B9SquareFull`. It reuses earlier `B9Band9_10_27` and `B9Band9_28_35`.

For the final dispatch build `Wave9Cases` then `SubmissionWave9`.
Build the three certificates in separate processes. They each end with
an axiom audit; only the ordinary Lean axioms are expected. Do not import
`ArchiveDrafts` or treat exact external arithmetic as a kernel proof.
