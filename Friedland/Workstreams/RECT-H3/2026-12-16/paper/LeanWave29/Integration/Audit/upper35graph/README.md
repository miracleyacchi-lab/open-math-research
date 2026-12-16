# Upper35 compiled import graph

The actual compiled closure of U35Final has **271 project modules**,
163 in the Upper35 series and 108 reached via earlier project
dependencies. The scan stopped at 39 direct library module names
(Lean, Init, Std, Mathlib and the other namespace roots listed in the
audit source). It rejected any project declaration tagged as an
axiom. No such tag was found. Declaration metadata is not proof replay;
the leanchecker receipts have their own exact scope. This post-build
audit is never imported into the proof.

PROJECT_OBJECT_SHA256 identifies the actual checked-build objects.
COLOCATED_SOURCE_SHA256 lists 270 corresponding same-directory sources;
ALTERNATE_SOURCE_SHA256 lists 1 source candidates found elsewhere
on the search path, **not independently confirmed as producing those
objects**. 0 source names were not found on the search path.
Changing build locations may change object hashes.

Reproduce with Lean 4.33.1 and mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474,
placing the project modules and library directories on LEAN_PATH:

    lean -j1 -M1800 -DwarningAsError=true U35GraphAudit.lean

A separate, lighter source-storage audit is in validate_series.py. From
the directories containing the original compressed files, run it on
assembly13to24, then the 13, 14-15, 16, 17, 18, 19-20, 21-22, 23 and 24
packets in that order. It compares every chunk, raw Lean source and
object identity manifest and checks the minimal 163-module import order.
The included series.log reports the original success. This consistency
audit by itself does not prove the imported mathematics.
