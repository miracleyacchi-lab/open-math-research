# D8 endpoint: physical retained arms at terminal mark 436

This delta leaves the frozen physical pair-basis table and terminal factors unchanged.
For row 0 the table link proves a single concrete-column statement indexed by Fin 13.
For rows 1–10 the analogous links read one old physical table row each (38 words).
No coefficient-equality hypothesis is manufactured from external arithmetic: the link is a definitional equality with the old Lean object.

The local Check files prove masks, a packed dot-product equality, and no-carry bounds.
The Arm files consume those equalities as theorems and pass them through
zmod_product_row_of_exact_pack and the original exact retained-arm coordinate formula.
An AllArms file aggregates only the 11 selected row identities needed by
terminal_step_of_exact_factors1147, not every arm of the 49-row terminal matrix.

Acceptance is per-module: log/{module}.accepted binds source, object, strict log,
and independent-kernel log SHA-256. Missing receipt means not accepted.
The initial default-depth diagnostic is kept separately; diagnostic failure is not a mathematical failure or proof.
The pre-existing recursion-depth option used in the fixed-project branch was used
without changing -j1/-M3350, the guarded availability floor, or independent verification.
No official D8 exclusion is implied: the actual fresh373/fresh374 and B60 tail and
full preceding physical carry still have to be supplied.

Reproducibility: from the workspace root, run gen_all.py with the source pinned
in INPUT-SHA256SUMS and the original terminal-factors.json; this reconstructs
rows 1–10 from the frozen row-0 Lean templates. No acceptance is assigned to
the Python preview: every actual Lean word link and computed contraction must pass strict and K.
The shared guarded commands are in replay.sh/replay-row.sh.

To recreate the stage from a Git snapshot, place the Verified and Pending D8TerminalLocal
Lean sources, the Replay scripts, and the log directory in one staging directory.
Extract AcceptedObjects.tar.gz inside that directory, verify OBJECTS-SHA256 and
each log/*.accepted from the stage, then continue with queue-all.sh <workspace>.
For regeneration, use gen_all.py <original BandD8WidePairCore1139.lean> <terminal-factors.json>
from the stage; neither object verification nor generation should rewrite an accepted
source's content.
