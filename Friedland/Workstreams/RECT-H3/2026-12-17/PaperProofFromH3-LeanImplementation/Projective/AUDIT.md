# PROJECTIVE / HIGHER fixed-pair conormal motion

This package implements the direction “every admissible solution of
`G_Γ g + G_Δ f = 0` integrates to an actual fixed-pair conormal arc” in
HIGHER §1, not merely stability of an already supplied arc.

Paper reference: `53cb39adbdab13938d59043c48fdb7ce2bc1578b`,
Friedland/Workstreams/RECT-H3/2026-12-16/five-rows-and-third-width/HIGHER.md
(blob 9890c05652b4bcc9e78cf9b9b0622a3c0901d); the fixed-pair fibre audit, §2.
The integrated proof slot is PROJECTIVE_COVER, row 10.

* `ProjectiveGaleArc130.genuine_kernel_arc_of_compression` starts from
  `A(t)=A+tE` and `U(t)=f+tg`. Pick constant P,Q with P*A*Q=1, form
  B(t)=P*A(t)*Q, and write
  N(t)=det(B(t))U(t)-Q*adj(B(t))*P*A(t)*U(t).
  It proves P*A(t)*N(t)=0 identically. At any allowed t with B(t)
  invertible, the rank upper bound and the rank of B(t) give
  ker(P*A(t))=ker(A(t)); therefore N(t)/det(B(t)) satisfies the actual
  kernel condition. From the base and first-order equations, the
  adjugate correction has coefficients zero in degrees 0 and 1. The
  theorem gives the resulting numerator coefficients explicitly.
* `ProjectiveFixedPairGale130.genuine_kernel_arc_of_maximal_line`
  removes the compression premise by choosing P,Q from a linear
  splitting onto the true range at the base point.
* `fixedPairGale_row` expands the fixed-pair Gale matrix entry in
  exactly the fixed frame of the corresponding pair annihilator:
  coordinate (h,v) is ∑_i Γ(h,i) [∑_j B(i,j,v) f(i,j)].
* `actual_fixed_pair_gale_arc` keeps the original row-rank condition
  of Γ(t) on a finite polynomial guard, reusing the rank-open result
  in ProjectiveArcAvailability127. The rank-max premise for G is
  only required at full-row-rank coefficient matrices on this line.

What is NOT closed: the fixed frames are inputs and must be supplied by
the same radial and contact configuration. The arc theorem requires an
admissible first-order pair (Δ,g); it does not prove the uniform bound on
the dimension of its space of support velocities or their image on the
true contact flags. In particular the availability of support-coordinate
directions for selected outputs, compatibility with the rational
reconstruction of contact flags under that motion, common record-base
dominance on the resulting generic defect open, small-contact lift
independence, and the HIGHER/PROJECTIVE final exclusion are not outputs.
No GridSpan or official H3 theorem is claimed.
