# Offline reproduction
Extract the ZIP in a separate directory. Python 3 with NumPy is required for matrix checks; no network or compilation dependency. In MSYS2 UCRT64 or another shell with Python/NumPy:

    sha256sum -c SHA256SUMS
    python -u audit.py coverage
    python -u audit.py local
    python -u audit.py global
    python -u residual.py
    python -u odd_limit.py
    python target_scan.py

`audit.py` uses exact modular row operations. The global test builds normals from actual pairs, independently builds the original 3-way tangent for formats of size <=750, and compares ranks. `residual.py` computes actual cross products, extends them to bases, recovers the limit equations, computes H_i, and checks the remaining weighted residual matrix. `odd_limit.py` verifies scale exponents and selected central limit minors by exact integer Bareiss determinants. For all tested matrices, intermediate int64 products and sums are within signed 64-bit range; p<=1000033. Inputs are deterministic. No floating-point rank tests. Finite tests are not universal proof.

Lean candidate only. Pinned toolchain requested: Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Pins are the user's specified versions, not freshly verified in this environment. From an already installed, pinned research project root (no fetch or install needed for this step), point to the extracted candidate without modifying the repository:

    lean --version
    lake env lean /absolute/path/to/extracted/ResearchVerification/Friedland/CyclicNormalTransfer.lean

Inspect the seven printed axiom sets. Only propext, Classical.choice, Quot.sound permitted. The command has NOT succeeded here; see environment.log. This is supporting algebra/arithmetic only. After review, if user later authorizes integration, copy only this module and append `import ResearchVerification.Friedland.CyclicNormalTransfer` to the existing root, preserving other imports. Run the pinned project's actual leanchecker root and official checker from its saved instructions; they were not available here. Do not regard the local compile (if successful) as official solution acceptance. No official submission file was made.
