# Square H2: fixed cross row-order audit (2026-12-11)

Target: `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2`.
Research base `f7c69de2ed6e24fb64bd9ab56841c95bfba302a2`.
Pilot `../head-core-912-pilot/OddHeadCore912.lean`, blob `7fe32209a7ab7527c9e74e28216eb409f3f9ac12`.

The previous offline fixed-order diagnostic grouped cross rows by side, then point, then arm coordinate. The actual `HeadCoreFactorPort.xeCode` uses point, then side, then coordinate. The original dynamic Lean checker is not affected. For `a=9`, the old row index `18*s+2*t+d` must become `4*t+2*s+d`; all indices are zero-based. This is a bijection of the 36 genuine rows. A correct fixed replay checks the actual selected original rows, not merely their ranks under another ordering.

`python cross_index_check.py ../head-core-912-pilot/OddHeadCore912.lean` reproduces both orders from the retained factors. Python checked the previous offline row selections themselves; an independent JavaScript calculation read the exact GitHub pilot blob. All 12 ordered cross sectors fail at zero-based pivot 3 if the old numeric indices are used literally; all 12 pass all 36 pivots after relabeling, and all 12 pass with freshly computed row orders in the actual Lean indexing. No factor changes. The previous local and stack selections are unchanged in the Python replay. Core initial rank 90/144, all four local boundary ranks 180/180, stacked core rank 144/144. Corrected search coefficient-update count (local + stack + cross): 12,245,473. This is a count, not a Lean timing.

This is an exact integer audit, not a new Lean or official proof. FixedHeadCoreCheck from the preceding offline work is not yet connected to HeadCoreFactorPort.bounded; the latter still expects the original dynamic localOK/stackOK/crossOK checks. Do not substitute fixed row arrays into that theorem without a sound connecting interface. No active source or import is changed. The 912 diagnostic CI 48633322093 failed, and H1 PR 227367 is still open/unmerged with mergeable=false at inspection. Full H2 and official checker remain incomplete.
