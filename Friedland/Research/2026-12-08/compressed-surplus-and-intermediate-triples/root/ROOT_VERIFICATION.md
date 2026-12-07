# Root verification and evidence limits

2026-12-08 JST. The integrated mathematical proof was reconstructed and checked alongside two independent final audits. The source copies include the exact assigned parent, original extended-core equations, the width-one/two borders, the earlier scalar and Borel proofs, the exact pair and concurrent triple statements, and the later overmarked-square proof and report.

## Original equations, not producer residuals

`verify_compressed_literal.py` reconstructs actual radial rows and mixed-head rows, solves each radial system, and then checks homogeneous and augmented ranks. It retains both original core-tail terms. No saved Schur matrix or kernel is imported. E-pair marks, the exceptional five-slice group, the ordinary triples, adaptive coordinate permutations and padding are actual factor arrays.

All18 controls passed over GF(1000003). They include the six size-three ideals, mixed ideals of sizes5,7,9,11, the three long axis ideals of size11, padding, and the relaxed-core instances at a17,a21,a23,a29. The chosen finite-control scale is R=6^gamma+13; no claim is made that this particular scale works in every arbitrary dimension. The proof selects one common positive integer outside finitely many roots instead.

The scalar gadgets were reconstructed over Q: the small minors are170 and -42859404288, and the five-slice positivity margin at exponent4 is283173923666. These are exact integer identities.

## Central tangent controls

`verify_dependent_core.py` constructs every original central tangent column and every actual pair product. Its five cases all passed:

| nu | a | gamma | Central dimensions | k | Actual central rank |
|---:|---:|---:|---|---:|---:|
|3|21|5|16 x6 x6|17|442|
|3|35|11|24 x7 x7|29|1044|
|3|17|5|12 x4 x4|14|192|
|1|21|7|14 x3 x3|7|112|
|3|23|7|16 x5 x5|19|400|

All three pair-product lists have rank k in each case. Actual small integer factors and exact modular ranks are saved. The theorem for arbitrary support dimensions is the tensor-sector identity and pair-core proof, not a generalization from these five examples. In particular no original dense `a x m x m` Jacobian at a huge tail width was computed.

## Separate arithmetic and graph checks

The arithmetic collaborator's original-matrix checker passed20 tail endpoint controls,7 divisibility/forward-interval controls, and92 original full-tangent/first-arm prefix ranks. Its four graph configurations are `(s,e,c)=(2,0,6),(2,1,6),(3,1,9),(2,2,8)`, tested at both1009 and1013 with reversed pivot direction in the latter. All eigenbasis selections passed on their first trial. The recorded arrays generate actual points and actual product probes.

The root read the checker and its status, dimensions, traces and saved factors. These are independent of the radial verifier and substantiate the local graph derivation. The all-parameter conclusion is proved by simultaneous nonzero polynomial minors and the all-prefix symbolic construction.

## Corrections and status

Review corrected type-sensitive wording for the graph operator's dual eigenvectors, the distinction between conormal and its dimension, an ambiguous notation for the next-surplus interval endpoint, and the scope of the bounded-grid transfer. None required adding a new mathematical assumption.

For the four relaxed-core cases, the proof only needs the actual restricted-core value or an upper bound. A positive bound is not promoted to an unrestricted generic-corank equality. For a29, no assertion that its central rank equals the lower bound696 is made.

The new concurrent overmarked-square report records82 templates and8 direct controls. Those executions are attributed to that pinned source and were not rerun or counted among this bundle's controls. Its local range t>c complements the new graph range t<=c.

The parent remains OPEN. Local Lean/lake was unavailable, no geometric Lean verification or official parent submission was performed, and no global literature-priority claim is made. The mathematical proofs and code are preserved together so that their hypotheses and limitations remain reviewable.
