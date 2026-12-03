# Reproduction (offline)
Extract archive to a separate directory. Python 3 + NumPy and SymPy required for finite checks; no network. In MSYS2 UCRT64, with those dependencies already installed:

    sha256sum -c SHA256SUMS
    python -u planner.py
    python -u verify.py
    python parity.py

planner.py regenerates deterministic plans.json and scans the stated finite range. verify.py checks the actual projected primary/incoming maps and a finite nonzero-epsilon Gale map; direct tangent checks for ambient dimension <=950. Uses int64 modular arithmetic with primes <=1013 and small inner-product dimensions, far below overflow. No floating-point rank. Retried first rejected local draw is logged; no false success.

Lean candidate module path `ResearchVerification/Friedland/HierarchicalTransfer.lean`; user pins Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. In an existing pinned project root (do not fetch or modify merely to test), run:

    lean --version
    lake env lean /absolute/path/to/extracted/ResearchVerification/Friedland/HierarchicalTransfer.lean

Inspect the five printed axiom sets; allowed only propext, Classical.choice, Quot.sound. This is a candidate and not a full proof. If the module compiles and user later authorizes integration, copy only the new module, append import ResearchVerification.Friedland.HierarchicalTransfer to the existing ResearchVerification.lean without replacing other imports, and use the pinned project's actual leanchecker root and axiom audit from its instructions. Those files and tools were unavailable here. No formal one-file submission exists and this cannot be substituted for the original theorem. No GitHub operations were attempted.
