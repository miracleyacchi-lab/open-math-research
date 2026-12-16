# C / Lean literal progress, not a GridSpan theorem

The index binds the layout and **52 of 87** arithmetic proofs for
(12,89,95), using distinct indices in ORDER. These are ordinary Lean
checks, not numerical estimates. The existing roster is unchanged at
this checkpoint. No inference on common grid surjectivity, independent
whole-project replay, or official acceptance is made.

All large proof files can be regenerated exactly, avoiding a second copy
of the completed packet. The C++ accelerator is optional; Python also
contains a direct version of the same first-pivot GF(5) calculation.
The stored initializer and the generator are not trusted proof inputs:
Lean checks every product after elaboration. Use Python 3 and NumPy.
The SOURCE_SHA256 gate must pass. OBJECT_SHA256 records this specific
local build, not a portability requirement for other Lean installations.

    sha256sum -c SHA256SUMS
    c++ -O3 -std=c++17 fast_inverse.cpp -o fast_inverse
    OPENBLAS_NUM_THREADS=1 python3 regenerate.py out
    (cd out && sha256sum -c ../SOURCE_SHA256)

After the three source dependencies in INPUT_SHA256 are available, use
Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. For
example in a project with built imports on LEAN_PATH, also add out to
LEAN_PATH and compile one source at a time:

    cd out
    while read -r m; do lean -j1 -M1800 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ../ORDER
