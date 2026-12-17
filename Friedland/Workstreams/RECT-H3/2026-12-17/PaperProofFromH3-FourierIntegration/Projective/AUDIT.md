# HIGHER §1: admissible word velocities on one fixed pair

This advances the fixed proof following `actual_arc_third_conormal` in
Wave130. Pinned source: commit
`53cb39adbdab13938d59043c48fdb7ce2bc1578b`,
`Friedland/Workstreams/RECT-H3/2026-12-16/five-rows-and-third-width/HIGHER.md`
(blob 9890c05652b4bcc9e78cf9b9b0622a3c0901d), §1. The identifying paper
calculation is section 2 of the audited HIGHER actual-fibre note.

1. For the same family, set A=G_Γ and E=G_Δ, fix a kernel word f and a pivot
   compression P A Q=1, and put A(t)=A+tE, B(t)=P A(t)Q. On the open where
   det B(t)≠0 and A(t) has no higher rank, im(A(t)Q)=im A(t).
   For t≠0, E f=t⁻¹ A(t) f lies in this true image. Thus with e=Ef,
   `det B(t) e − A(t) Q adj(B(t)) P e = 0` as a polynomial.
   Evaluating at zero gives e=AQP e; the compatible word velocity is
   g=−QP e. `velocity_lift_of_maximal_line131` includes the choice of
   compression and requires only a nonzero guard for the rank maximum.
   This is an exact specialization argument over an infinite field.
2. `row_support_iff131` and `word_velocity_iff131` identify the full image of
   the coefficient-row variation as P_f^H, using the same original marked
   values (P_f is their span). There are no independent cell choices within
   a row and no padded restrictions. `coefficient_velocity_lift131` applies
   Step 1 to every actual coefficient variation on the full-row-rank
   chart of Γ+tΔ. `support_word_third_arc131` uses the support-row criterion
   alone to build an actual third-quotient conormal arc, with exactly the
   prescribed allowable word derivative g.
3. `support_rows_le_base_range131` gives P_f^H ≤ im G_Γ and
   `actual_word_velocity_finrank131` derives ν+hp for the space of
   admissible actual word directions by restricting G_Γ and applying
   rank-nullity. This is the paper's first dimension in §1, not the
   dimension of the later quotient flag motion.

Unchanged premises: the fixed marked pair-annihilator frames are given;
the base Γ has full row rank, f is in the kernel, and the actual coefficient
fibre rank is maximal at Γ. The argument does not give actual simultaneous
contact-flag reconstruction on the arc, the support quotient-motion rank
ν+rw−cp, the common geometry of independent small-contact lifts, actual
contact-flag density on the common PROJECTIVE record base, or the final
HIGHER exclusion. There is no new GridSpan, covered parameter region,
or completed official H3 branch.

The next direct step in the same proof is descent of the raw support
velocity modulo P_f through the actual marked word onto a map
P_f → W/P_f. A polynomial-chart route is to extend the adjugate
perturbation lemma to a polynomial matrix with prescribed first two
coefficients, interpreting (A(t)−A(0))/t as a polynomial. This would
show that derivatives of marked-word relations remain in P_f on the
same constant-support-rank guard. It is not part of this packet.

Guarded build/replay of all checked modules in order:
```sh
./run.sh ProjectiveVelocityLift131 check
./run.sh ProjectiveSupportRows131 check
./run.sh ProjectiveSupportDimension131 check
```
Lean and checker outputs in VERIFY.tsv. No repository writes.
