import CommonHardG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {a : ℕ}
def derivativeAt (i : Fin a) (c : Fin a → ℂ) (u : Fin a → W) : W :=
  ∑ j, (c j/(slope j-slope i)) • (u j-u i)
/-- With the selected donor relation and recipient annihilator fixed in
their quotient spaces, the reserved coefficient may be tuned in all
actual signed differences by changing one tilt coordinate. This result
proves the numerical nonvanishing of the desired leakage, not just
existence of a new span direction. -/
theorem tune_derivative (D R : Submodule ℂ W) (i l q : Fin a) (hi : q ≠ i)
    (c d : Fin a → ℂ) (hc : c q ≠ 0) (u : Fin a → W) (w : W)
    (hwD : w ∈ D) (hwR : w ∈ R)
    (H : W →ₗ[ℂ] ℂ) (hH : H w ≠ 0)
    (α F B : ℂ) (hα : α ≠ 0) (hF : F ≠ 0) :
    ∃ η : ℂ, let u' := Function.update u q (u q + η • w)
      D.mkQ (derivativeAt i c u') = D.mkQ (derivativeAt i c u) ∧
      R.mkQ (derivativeAt l d u') = R.mkQ (derivativeAt l d u) ∧
      α * H (derivativeAt i c u') * F + B ≠ 0 := by
  classical
  let δ := (c q/(slope q-slope i))*H w
  have hδ : δ ≠ 0 := mul_ne_zero (div_ne_zero hc (slope_sub_ne hi)) hH
  obtain ⟨η,hη⟩ := tunable_leak (H (derivativeAt i c u)) B α δ F hα hδ hF
  refine ⟨η,?_⟩
  dsimp only
  let u' := Function.update u q (u q + η • w)
  have hD : w ∈ LinearMap.ker D.mkQ := by rwa [Submodule.ker_mkQ]
  have hR : w ∈ LinearMap.ker R.mkQ := by rwa [Submodule.ker_mkQ]
  have hfix (S : Submodule ℂ W) (hs : S.mkQ w = 0) (j : Fin a) :
      S.mkQ (u' j) = S.mkQ (u j) := by
    by_cases h : j=q
    · subst j
      rw [show u' q = u q+η • w from Function.update_self q _ _,map_add,map_smul,hs,smul_zero,add_zero]
    · simp [u',Function.update_of_ne h]
  change D.mkQ (derivativeAt i c u') = _ ∧ R.mkQ (derivativeAt l d u') = _ ∧ _
  refine ⟨?_,?_,?_⟩
  · simp only [derivativeAt,map_sum,map_smul,map_sub,hfix D (LinearMap.mem_ker.mp hD)]
  · simp only [derivativeAt,map_sum,map_smul,map_sub,hfix R (LinearMap.mem_ker.mp hR)]
  · have he : derivativeAt i c u' = derivativeAt i c u +
        (c q/(slope q-slope i)*η) • w := derivative_change i q hi c u w η
    rw [he,map_add,map_smul,smul_eq_mul]
    simpa only [δ,mul_left_comm (c q / (slope q - slope i)) η _,
      mul_assoc] using hη
#print axioms tune_derivative
end
end RectangularH3.G59
