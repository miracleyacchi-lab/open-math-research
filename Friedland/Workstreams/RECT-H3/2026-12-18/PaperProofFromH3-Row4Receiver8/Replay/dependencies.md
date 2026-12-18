# Reproduction and dependencies

Pinned parent: 895feb379fb71ad4d43886e92922e598baf264f4.
Use prior proof oleans on LEAN_PATH and their Lean toolchain.
`python Replay/check-local.py` executes strict Lean and independent
kernel checking in dependency order.

The exact PairedFirstExact153.json input has SHA256
ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f.
Use the published receiver-5 third generator with `--receiver 8 --wave 179`
to replay receipt generation. Arithmetic comparisons are not Lean rank proofs.
The shared receiver prefix and all earlier proofs are unchanged.
No official H3 checker or full item closure is claimed.

`generate-assembly.py` generates the four small common assembly modules
from the pinned receipt, the earlier same-parity packet's Proof directory,
and the immediately preceding prefix file. Regenerated receiver-8 source
matches the checked modules byte for byte. Receiver 9 is source-generation
smoke-tested only, not proved here; receiver 14 is explicitly excluded.
Each emitted module still needs strict Lean and kernel replay.
