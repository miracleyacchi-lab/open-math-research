# Upper35: terminal replays

Module-level Lean 4.33.1 replay succeeded for both merged modules.
Run after reconstructing the ALL_UPPER35_ORDER closure from the assembly
packet and all direct external dependencies, with the resulting directories
on LEAN_PATH. Use the full matching search path (including PencilHeadCuts).
 
    export LEAN_NUM_THREADS=1
    leanchecker -v U35Routes13to24
    leanchecker -v U35Final
 
These are separate module-level replays of the arithmetic dispatcher and
the exact mathematical field, not a fresh replay of every imported theorem
or official acceptance of H3.
