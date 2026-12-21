# File-level artifact delta
Run from the restored workspace root: `python3 file-deltas.py` for
file/name/size/SHA-256 and source provenance, or `python3 file-deltas.py
--summary` for added/removed Mathlib, private/server and IR columns.
No Lean/replay. Baseline f4f947b24f51c7b5c1c436e8b62f2686cd81392a.
Relative artifact paths are from that restored workspace. The graph is
a traversal of active source headers with checked-in or sealed source
selection (matches to identical .olean where found), not a trace of
runtime allocations or every dynamic extension loaded. Each listed
asset size and SHA-256 is from the actual active file. Exact active
source pairing is marked row-by-row. File hashes supplement, not
replace, the fixed toolchain/artifact manifests.

Wide→Direct adds 22 legacy .olean files / 6,161,256 bytes.
Direct→All adds 37 legacy .olean files / 11,802,144 bytes.
Wide→All adds 59 legacy .olean files / 17,963,400 bytes.
There are no removed files; no Mathlib, .olean.private, .olean.server
or [.ir,.ir.sig] additions in these three deltas.
