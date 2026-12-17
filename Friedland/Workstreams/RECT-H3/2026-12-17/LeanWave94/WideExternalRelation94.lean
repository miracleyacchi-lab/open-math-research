import WideOwnerSchedule93

/-! Dual extraction on the actual schedule: no nonzero fresh coefficient can
be hidden in a combination of genuine old columns, even with overlapping
labels across different schedules. -/
namespace RectangularH3.FortyEight.Wide67
open Matrix Module MvPolynomial
noncomputable section
variable {a b r : ℕ} {η J : Type} [Fintype J]

theorem scheduled_relation_zero94 (D : ActualSchedule a b r η)
    (z : RawMarks a b r η → ℂ)
    (h : ∀ (F : Pair31 a b →ₗ[ℂ] ℂ) (v : Fin D.n → ℂ),
      ∃ G : Pair31 a b →ₗ[ℂ] ℂ,
        (∀ x ∈ D.space z, G x = F x) ∧ (∀ i, G (D.radials z i) = v i))
    (w : Fin D.n → ℂ)
    (hw : (∑ i, w i • D.radials z i) ∈ D.space z) : w = 0 := by
  classical
  funext i
  change w i = 0
  obtain ⟨G,hG,hv⟩ := h 0 (fun j => if j = i then 1 else 0)
  have hz := hG _ hw
  rw [map_sum] at hz
  simp only [LinearMap.map_smul, smul_eq_mul, hv, LinearMap.zero_apply] at hz
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hz

theorem actual_relation_exclusion94 (D : J → ActualSchedule a b r η) :
    Contact.Generic (fun z : RawMarks a b r η → ℂ =>
      ∀ (j : J) (w : Fin (D j).n → ℂ),
        (∑ i, w i • (D j).radials z i) ∈ (D j).space z → w = 0) := by
  exact (ActualSchedule.actual_correct D).mono fun z hz j w hw =>
    scheduled_relation_zero94 (D j) z (hz j) w hw

#print axioms scheduled_relation_zero94
#print axioms actual_relation_exclusion94
end
end RectangularH3.FortyEight.Wide67
