import X2OriginalMaximalBasicHall1444

namespace RectangularH3.X2
open Module Submodule
variable {K I J S : Type*} [Field K] [Fintype I] [Fintype J]

/-- After maximal basic Hall, the exact number still needed from the
unused routine bank is δ − min(δ,n), on the original quotient. Thus
the full count δ ≤ n+q, not a separate basic-count assumption, is the
correct condition for the remaining q actual routine sites. -/
theorem actual_short_hall_residual_count1521
    (H0 : Submodule K (I×J→K)) (col : S→I×J→K) (n q : ℕ)
    (hRank : finrank K (Submodule.span K (Set.range (H0.mkQ ∘ col))) =
      min (finrank K ((I×J→K) ⧸ H0)) n)
    (hTotal : finrank K ((I×J→K) ⧸ H0) ≤ n+q) :
    finrank K ((I×J→K) ⧸ (H0 ⊔ Submodule.span K (Set.range col))) =
      finrank K ((I×J→K) ⧸ H0) - min (finrank K ((I×J→K) ⧸ H0)) n ∧
    finrank K ((I×J→K) ⧸ (H0 ⊔ Submodule.span K (Set.range col))) ≤ q := by
  let R := Submodule.span K (Set.range col)
  have hB : finrank K (R.map H0.mkQ) = min (finrank K ((I×J→K) ⧸ H0)) n := by
    unfold R
    rw [Submodule.map_span,←Set.range_comp]
    exact hRank
  have hd := (R.map H0.mkQ).finrank_quotient_add_finrank
  rw [(Submodule.quotientQuotientEquivQuotientSup H0 R).finrank_eq,hB] at hd
  change finrank K ((I×J→K) ⧸ (H0 ⊔ R)) =
      finrank K ((I×J→K) ⧸ H0) - min (finrank K ((I×J→K) ⧸ H0)) n ∧
    finrank K ((I×J→K) ⧸ (H0 ⊔ R)) ≤ q
  omega

#print axioms actual_short_hall_residual_count1521
end RectangularH3.X2
