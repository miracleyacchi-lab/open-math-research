# Non-destructive local reproduction (MSYS2 UCRT64)
Extract this archive into a new directory, outside any existing repository. Run from the extracted directory:

    sha256sum -c SHA256SUMS
    python verify.py
    python global_check.py

Requires Python 3 and NumPy. `python core_seed.py` independently verifies the core determinant and right inverse; it regenerates the included Lean candidate in the extracted directory, so verify the manifest before running it. It uses only the Python standard library. No network or git is required.

Lean: from a separately existing configured project root with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, run:

    lake env lean /absolute/path/to/extracted/ResearchVerification/Friedland/RSNormalCore.lean

This is a candidate auxiliary module. Check both printed axiom lists (only propext, Classical.choice, Quot.sound allowed); if the finite `decide` proof exceeds limits, replace with explicit finite sums / `norm_num` proof using the provided right inverse, not `native_decide`. No compilation or axiom audit has occurred here. After successful review, copy to ResearchVerification/Friedland/RSNormalCore.lean and add its import once in ResearchVerification.lean (do not overwrite existing files). Use the existing configured explicit leanchecker root; its exact command could not be recovered during GitHub pause. No official one-file submission exists: the original theorem is still unproved. The geometrical arguments in PROOF.md have not been formalized.
