# Offline reproduction (MSYS2 UCRT64)
Extract ZIP into a new folder. From that folder, with Python and NumPy installed:

    sha256sum -c SHA256SUMS
    python -u planner.py
    python -u verify.py
    python -u surplus.py
    python -u local_long.py
    python -u scan_first_order.py
    python -c 'from surplus import trial; [trial(*x,p,0,True) for x in [(7,7,9),(6,10,10),(5,8,8),(8,10,16)] for p in (1009,1013)]'
    python -c 'from surplus import trial; [trial(*x,1009) for x in [(3,3,3),(3,5,5),(3,7,7),(3,4,4),(3,4,5),(4,4,4),(4,5,5),(5,5,5),(5,5,15),(5,8,27)]]'

planner.py overwrites only its own generated plans.json. To preserve manifest checks, perform verification before rerunning generators. Logs provided are actual executions; boundary runs intentionally allow rank failure for excluded formats. Finite search not a global proof.

Lean candidate: ResearchVerification/Friedland/MixedTokenCokernel.lean. User pins Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. In existing pinned project root run (replace absolute path):

    lean --version
    lake env lean /absolute/path/ResearchVerification/Friedland/MixedTokenCokernel.lean

Check actual printed axiom sets; allowed only propext, Classical.choice, Quot.sound. No local Lean executable, so compile status unverified. Exact official checker root and theorem source were not available in the mounted archives. Only after successful compile and explicit remote authorization, add this new module and append its import to existing ResearchVerification.lean (do not overwrite), then use project's actual checker root, audit and CI instructions. Do not submit this helper module as original conjecture. No remote operations attempted.
