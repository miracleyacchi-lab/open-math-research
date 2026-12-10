# Verification status

Replayed the original integer scheduling algorithm and verified each reconstructed row against the actual arithmetic gate. Counts: 372 formats, 5015 blocks, 1647 ambient, 3368 closed structured, 0 exact structured. Exactly 47 omitted literal formats. All new Lean modules are uncompiled; local Lean and full checkout absent. No official checker, PR or merge claimed. The source contains no new axioms or sorry. Changed text blob budget and exact target routing checked; full local guard not available. Normal strict CI retained. Prior workstream and unrelated concurrent Erdős commit preserved.

Readback detected literal escaped newline separators in the emitted arrays. Replaced only the 4643 separators with actual line breaks in all sixteen files; verified 372 theorem declarations remain and no escaped newline separator remains. No numerical datum changed. The first commit must not be treated as compilable; corrected revision awaits Lean.
