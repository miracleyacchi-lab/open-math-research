# Dependencies and reproduction

Pinned prior receiver-10 commit:
0d2ca0f08c998aac747367f4bbeab1d9822bc2e2.
The exact original receipt PairedFirstExact153.json has SHA256
ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f.

Use prior checked modules on LEAN_PATH and their matching Lean
toolchain; `python Replay/check-local.py` runs strict Lean and
independent kernel checking in local import order. One worker is used
for each check. Each local Lean source has a successful replay log.
JSON and comparison logs record exact indices, not rank validity.

The four new opens reuse the already checked frozen nested, physical
source, receiver export, and prefix results. The final dependency is
`pilot_grid_of_receiver_prefix` from SplitReceiverPrefix178.
The regular assembly generator was used as a starting point for
receivers 11–13, with the one-donor receiver 13 adjusted to use only
its actual frame. Receiver 14 is an explicitly verified 38-seat edge
case. Its third data uses the published subset-aware generator.
Standalone slice existence wrappers were omitted.
