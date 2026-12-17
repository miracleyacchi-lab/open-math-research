# HIGHER §1: contact ranks on the actual fixed-pair flag fibre

The rank difference for a projected kernel is exact:
dim X(ker F) + rank F = rank [F; X]. No assumption of independence
or general position is used. For an actual fixed marked tangent Y,
adjoin unconstrained inputs to F and adjoin Y to X on those inputs.
The new projected kernel is exactly X(ker F)+im Y. Therefore the
inner annihilator is exactly Z∩(im Y)^⊥, not an independently sampled
g-plane. These are new dimension computations reusing the established
bordered-kernel interpretation of restricted Hessian radicals in
MixedContactHessian.project_radical, not a second Hessian proof.

Use F as the direct sum of contact border matrices formed from
the same Gale words and the fixed actual pair tangents; X projects
to the velocity coordinates and sums their actual quotient images.
The uniformly corresponding stacks provide rank guards for the
contact flag along the physical Gale arc. This module does not assert
that the actual Gale arc on a dense base comes with these rank guards;
it does not prove the finite-fibre premise hF or GridSpan by itself.

Paper locations at pinned 53cb39adbdab13938d59043c48fdb7ce2bc1578b:
2026-12-16/five-rows-and-third-width/HIGHER.md
(9890c05652b4bcc9e78cf9b9b0622d22a3c0901d), §1;
2026-12-16/affine-fiber-and-split-global-ranks/CONTACT_FLAG.md;
2026-12-15/uniform-high-rank-contact/LIFTS.md, first section.

## Checked fixed-fibre connector

same_arc_actual_flag_open uses the same support P(t) and same
contact constraint matrix F(t) at each t, retaining a single existing
regularity gate plus the guards of the finitely many actual stacks.
The outer rank is computed using F and [F;X]. Each inner rank is computed
using [F,0;X,Y_h]; the padded F has exactly the old rank, so no extra
guard is needed. The actual flag stays compatible with the support
and has the prescribed outer and marked inner dimensions; no independent
realization of a contact plane is invoked.

same_arc_actual_fibre_separates applies the checked regular-fraction
arc density theorem after restricting each physical support arc to
this common gate. It retains the exact F(t), P(t), and chosen support
coordinates at that very t. The labels fixed by X,Y_h do not move.
actual_fibre_some_chart turns pointwise finite flag-chart coverage
of the resulting dense fibre into one dense chart; the chosen chart
may depend on which fixed pair fibre is being used. This is the
correct shape of hF for finite_fibre_chart_bound88.

## Assumptions still to discharge for HIGHER

These are conditional real-family lemmas: the actual W95 Gale-word
arcs, selected independent P coordinates, genuine symbolic F(t)
made from each arc's D_h(t), H_h(t), and the three rank guard families
must meet the premises jointly on a dense set of fixed pair records.
The paper recipe for F(t) may use all the marked Gale words as rows
of D_h(t), since they span the support; this avoids choosing a moving
basis of P(t). The known actual border-radical equality supports this
construction. The polynomial-max-rank results in PaperPolynomialRankGuard91
and PaperNestedRankGuard92 can produce the guards once the base is shown
to attain those ranks on one genuine family. The proof here does not
establish that common generic base, nor does it assume that individual
nonempty loci in arbitrary unrelated constructions intersect.

No full hF instantiation of HIGHER is being counted, and no GridSpan,
complete PaperInputs field, or official H3 is proved.
