# Small-width extension certificates

This atlas extends the initial b≤6 package. Each slice theorem covers every
strict c of its indicated (a,b), using three kinds of checked proof:

- the packed binary tangent right inverse (same PackedGF2 as before);
- the packed ternary tangent right inverse (two bitplanes, no native_decide);
- general nodal, diagonal, and short-third-axis theorems. When only the
  plateau top is certified, a coordinate projection preserves the label
  count and the grid theorem is recovered by the already verified bridge.

The ternary planes are interpreted as x+2y modulo 3; if both bits are set,
the digit is zero. Addition normalizes overlapping bitplanes and applies the
nine-case ternary addition rule in parallel. Scalar multiplication is a
selection of the unchanged, swapped, or zero pair. TernaryTangent proves
the decoding rules as finite Boolean identities, uses the same literal
three-arm tangent matrix and shows that the concrete checker produces a
genuine right inverse in ZMod 3.

## Reproduction

Use the pinned Lean/Mathlib installation. Build the original b≤6 package,
and import its BinarySmall, BinaryTangent and PackedGF2. Also make the
verified NodalPlateau, ShortEven, ShortPlanes and existing common
dependencies available. Build each new PackedGF3/GF2Data/GF3Data module
using Lean directly; the checkers need no Mathlib evaluation. Build
TernaryTangent, the BinaryScope modules, and BinaryThroughSeven/Eight in
this order, with Lean -j1 -M3072 -DwarningAsError=true.
 
To recreate binary data from the factor triples, run atlasgen.py in the
directory containing the associated wit-*.json files. It does not replace
existing binary data modules. For ternary data run ternary.py with a b c
and the corresponding tern-*.json file in place. The script replays exact
integer elimination modulo 3 and performs a literal right inverse check.
These scripts are optional: the generated data is checked by Lean without
trusting any Python, NumPy or C++ code.
