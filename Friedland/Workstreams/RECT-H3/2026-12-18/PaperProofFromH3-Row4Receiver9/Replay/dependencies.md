# Dependencies

Pinned parent: 2ab82efadfe1ef7cc6695bfd1dfe8445ba49f191.
Use the previous proof oleans on LEAN_PATH and their Lean toolchain.
`python Replay/check-local.py` uses the exact imports to run strict
Lean and independent kernel replay. The paired input is
PairedFirstExact153.json with SHA256
ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f.

For assembly generation use the receiver-8 packet's `generate-assembly.py`,
receiver-7 Proof directory, receiver-8 prefix source, and
`--receiver 9 --wave 180 --type-wave 178`. The receiver-5 third generator
was used with `--receiver 9 --wave 180`. These generators do not change
the previous proofs or replace kernel checking. No official H3 checker
or full item closure is asserted.
