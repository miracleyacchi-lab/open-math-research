# Dependencies and checks

Pinned parent: cc3e1e6b848e57f2cc7152540f5b50b41a9938fc.
Use prior proof oleans on LEAN_PATH and their Lean toolchain.
`python Replay/check-local.py` runs strict Lean and an independent
kernel check, in exact import order.

The pinned PairedFirstExact153.json input has SHA256
ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f.
The receiver-5 third generator was used with `--receiver 10 --wave 181`.
For common assembly source, use the receiver-8 generator with its own
Proof directory as same-parity templates, the receiver-9 prefix file,
and `--receiver 10 --wave 181 --type-wave 179`. Omit the redundant
`receiver10_full_slice` wrapper and the two unused slot aliases in the
generated draft; these are not dependencies of the final open.
The arithmetic comparisons are not rank proofs. No official checker ran.
