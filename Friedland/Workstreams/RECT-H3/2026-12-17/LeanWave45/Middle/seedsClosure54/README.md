# Replay index for the Early49Seeds compiler receipt

This is a candidate **source** rebuild index, not a fresh Lean check.
There are 323 local imports including Early49Seeds.lean itself, and
57 library imports. 284 existing sources are pinned by original bytes
through BASE.tsv at miracleyacchi-lab/open-math-research revision
`247535ff733d9e459fdc459c851f9494959c57f5`. Those include the 13 sources
from the earlier sixth-excess closure (*not* additions of this proof).
38 older sources are original Generated members identified by MEMBERS.tsv
and the Git IDs of their exact blocks in PARTS.tsv.

To restore, create a fresh packet directory containing this index and
an src subdirectory with **only** Early49Seeds.lean from the seeds54
receipt. Copy restore.py from the already published sixth53freeze
reconstruction packet, preserve the same ORDER and SHA files, and run
the script against a full checkout at the revision above. It will
verify all archive parts by Git blob ID and each restored source by
SHA256. Use pinned Lean 4.33.1 and mathlib
0df444a360eaa60ab8c11dca51a86af692955474. For a cold build, start with
only the restored source tree and pinned libraries and compile ORDER
one module at a time under the same memory guard as before. Recovered
sources, cold Lean build, and isolated environment replay are distinct.

Relevant non-identical stale source-only copies and duplicate object
selections at initial inspection are recorded by content hash, not by
system path. Current compilation was against the selected imports.
