# Independent static audit of the eleven-dimensional closure

2026-12-07 JST. Reviewed by the separate odd-geometry agent. This is a static mathematical/code audit and exact file/table reconciliation; the full finite-field suite was not rerun here.

## Verdict

PASS for the stated computer-assisted theorem at every square width m>=11, conditional on the pinned universal width-two border and uniform odd-grid proof. No missing local-to-global equation, incorrect core dimension assumption, rank-count discrepancy, or incorrect fixed-factor quantifier was found. No geometric Lean or official acceptance is thereby asserted.

## Exact checks

- All 14 rows of the proof table agree with the actual certificates and both producer/independent result files. SHA256 identities of all 14 factor certificates agree in both result files. Rank traces agree exactly.
- The independent totals are 14 finite certificates, 232 local head blocks, and 7,986 ordered cross-head pairs. All recorded cross heads are full at the primary prime1009.
- The producer uses increasing-column Gauss--Jordan elimination; the independent checker uses reverse-column, last-pivot forward elimination. Its back substitution correctly constructs the core kernel despite the reversed pivot order.
- Independent literal coefficient construction includes first, second and third derivative families. Reverse ordering of rows changes no row space. The core coordinate ordering agrees with the kernel ordering.
- For each local matrix L, computing ker(L_border^T) and multiplying its transpose by L_core K is exactly the compatibility condition for a common core tensor. Full border-column rank and full stacked compatibility rank prove the local/core sector vanishes.
- The operators X diag(t) X^-1 and X diag(s) X^-1 have the right first-factor conventions. On dual coordinates they transpose; commutator invertibility is unchanged. Every ordered pair is checked, and the same actual mixed points and pure factors are used throughout.
- Global exported points put each two-coordinate head in its own position, share the last h core coordinates, and append the same core marks. Reversing point order is harmless.
- The dense C++ checker constructs the full original three derivative families and uses valid rightmost-pivot elimination over the recorded primes. Its source SHA256 matches the proof. Existing dense logs give ranks1331,1584,2475 at widths11,12,15 respectively; these are exactly the ambient dimensions. No new dense computation is claimed by this audit.
- The parity correction formula, permanent even/odd thresholds144/441, induction point count, and bounded-grid polynomial argument are consistent with the theorem.

## Reproduction notes

The a11 independent checker imports no producer code and accepts the saved compact certificates directly. Its final main routine expects all14 cases, including the later-added width36.

The a13 portable manifest independently passed all48 listed file hashes and sizes. Its final close_thirteen.py already generates all21 nongrid/non-torus seeds, including16 and55. The historical supplement script is unnecessary for clean reproduction; the proof's command list correctly omits it. If that historical script is retained, label it as a historical stage to avoid duplicate summary rows if someone executes it after the completed generator.

## Reviewed file identities

| File | SHA256 |
|---|---|
|PROOF.md|e7b22b7e7e5243a44c773a6900a965560ab3117bc1f229662eec4ebdad28a67a|
|generate.py|fd25cbaa7224274c82de9ecab29d1ebf389512bd5735e2698fd429af67d840eb|
|replay_independent.py|3c462b18ba51b8d1007da5aa7d346d61492d9d23608f65c24bbf44a893051c59|
|independent_results.json|3307c93ffea6da1ac77731b02178d8ae49c8c8819f55157480ed81deebf7a244|
|generation_results.json|d866e5b487b726dcf866b0e9e722c217b4a0da59d41bc5c8b61795c2e83fa197|
|literal_jacobian.cpp|abe585bdf652381222df8046b5e5750d406b364783186334fbfbb6a442825916|
|literal_small_results.json|326b6e9a8800e93f195535e189d2041007b3a6e2e57c55fc627e42d477b677ed|
