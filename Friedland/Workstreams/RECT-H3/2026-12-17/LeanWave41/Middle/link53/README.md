# Composable rank-key witness extraction

Lean 4.33.1 plus the inherited pinned mathlib and local dependencies.
With imports from DIRECT_SOURCE_SHA256 on LEAN_PATH, use:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early48Link.olean Early48Link.lean

All six printed theorems use only propext, Classical.choice, Quot.sound.
The proof is generic in a list checked by passed, or more generally in
a list carrying the fully quantified Trust proof. Lookup first identifies
the actual critical rank, then uses the strict endpoint inequality to
ensure any query with the same rank is a projection, in the third axis,
of a checked grid witness. No assumptions about injectivity of labels,
genericity of witnesses, or completeness of the list are needed.
An unsupported row is not asserted to be a counterexample.
This is an ordinary compiler pass, not an independent replay.
