# EXCEPTIONAL_COLUMNS §1: periodic placement

Verified with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Compile UpperColumnSchedule.lean with a single thread and warnings as errors. No prior H3 proof imports are required.

The periodic sequence fills each column j with the next min(q_j,k) residues. For marked row i, the first k occurrences are at positions k*l+i for l in Fin k. Under k*k ≤ sum_j min(q_j,k), every selected position is allocated inside a column. Within each column, distinct slots have distinct residues, so the k selected positions for a fixed row are in distinct columns. The conclusion constructs the selected column embedding and the actual slots. It includes no arithmetic assumption about quotient dimension other than this exact capacity inequality.

This is the new combinatorial part of the marked-center rank witness. It does not alone prove the respective matrix rank or any additional GridSpan case. The 206 prior upper packet GridSpan proofs are preserved separately.
