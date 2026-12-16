# FORTYEIGHT: retained jets to common owner incidence (Wave 25)

Base: 1227d0efd8a1a8ce87509def2cefa29814147747, including integration 406860f29b06ae98dba887dbedf753496ea0803d. Sources: FORTYEIGHT §§2–4, TORUS §1.1, MOVING_RADIAL, and Wave 18 OwnerLimit. Arbitrary dimensions; no samples.

## M — verified Lean statements

1. outside_motion_of_equations: if S is the kernel of F, simultaneous linearized equations for selected radials, moving outside radials and tangent sections yield a quotient motion. B represents minus the derivative of F. A left inverse of the quotient injection gives the extension.
2. moving_incidence_bound: each column relation C·R−A·X lies in the selected radial space Q. Apply the *same* motion for outside velocity (i,j) to **all** columns. It kills Q, giving exactly the row (Cᵢₑ [xᵢ⊗eⱼ])ₑ as the image of (D Xₗ)ₗ under one linear map. Its whole range costs at most the sum of the selected tangent dimensions modulo S, without an extra ρH.
3. relation_rank, relation_minor: independence of X modulo Q and independent A columns (e.g. identity pivot) force independent C columns and one nonsingular outside minor.
4. transported_generic_spark: one good minor and ordered-subset transport up to change of basis give full spark on a common principal open for the polynomial family.
5. marked_of_jets25: when p ≤ H+ρ and ρ > 0, generic jet and transport hypotheses yield MarkedIncidence with budget (H+ρ)w, using the literal radial products. no_jets_of_evaluation25 applies strict_owner_limit and BalancedExit, excluding this profile given uniform outside evaluation and the pointwise mixed test.

## C — verification

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. With the built Wave 2, 17, 18 dependencies, mathlib and this directory on LEAN_PATH, run:

    set -eu
    while read -r m; do
      lean -j1 -M3400 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean"
    done < ORDER

Logs record seven theorem axiom audits. BINARY_SHA256 is a local binary receipt, not a portability requirement.

## O — not a new unconditional H3 region

Still needed: construct retained lifts, independence and scalar relations from the generic defect, realize the section equations, supply a polynomial family with the stated transport, prove uniform evaluation (8), numerical tests and remaining branch coverage. The exit does not fill a new PaperInputs field or certify official H3.

A separate all-five leanchecker -v invocation terminated with status 137 and no usable receipt. This packet claims compiler success and named #print axioms audits only, not independent replay.
