import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Union
import FortyEightMixedExit133
import FortyEightGrowthIterate
import FortyEightEpsilon134

/-! Obtain the required inequality for every positive trial d by
choosing one actual minimizing code and one actual supported word.
The only lower-bound input is the simultaneous conditional sample
estimate for such words, not a premise about a minimizing v. -/
namespace RectangularH3.FortyEight
open scoped BigOperators Pointwise
open Module Submodule
noncomputable section

theorem supported_code_mixed_necessary135 {b n N rho : ℕ}
    (hb : 0<b) (hn : n≤b) (hrho : 0<rho)
    (C : Submodule ℂ (Fin N → ℂ)) (hrank : finrank ℂ C = rho)
    (hsupp : ∀ W : Submodule ℂ (Fin N → ℂ), W ≤ C →
      ∀ S : Finset (Fin N), (∀ w ∈ W, ∀ i ∉ S, w i = 0) →
        N * finrank ℂ W ≤ rho * S.card)
    (D : Fin b → Submodule ℂ (Fin N → ℂ)) {T Cost P : ℝ}
    (hcost : colRank D (C) ≤ P)
    (sampleLower : ∀ {W : Submodule ℂ (Fin N → ℂ)}, W ≤ C →
      ∀ (w : Fin N → ℂ) (S : Finset (Fin N)), w ∈ W →
        (∀ i, i ∈ S ↔ w i ≠ 0) →
        (N : ℝ)*(dimR W/rho) ≤ S.card →
        T*(dimR W/rho)-Cost ≤ ownerSampleMean133 (fun e : OrderedOwners133 n b =>
          tupleRank D W e)) :
    MixedNecessary134 n (rho : ℝ) (distinctProbability133 ℝ n b) T Cost
      (P/((b:ℝ)*rho)) := by
  intro d hd hgap
  obtain ⟨W,hW⟩ := exists_minimal D d C
  classical
  let S := Finset.univ.filter (fun i : Fin N => ∃ w ∈ W, w i ≠ 0)
  have hz (w : Fin N → ℂ) (hw : w ∈ W) (i : Fin N) (hi : i ∉ S) : w i = 0 := by
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,hne⟩)
  have hnon (i : S) :
      ∃ w ∈ W, (LinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i.val) w ≠ 0 :=
    (Finset.mem_filter.mp i.property).2
  obtain ⟨w,hw,hgood⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    W (fun i : S => LinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i.val) hnon
  have hS (i : Fin N) : i ∈ S ↔ w i ≠ 0 := by
    exact ⟨fun hi => hgood ⟨i,hi⟩, fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,hi⟩⟩
  have hρ : 0 < (rho : ℝ) := by exact_mod_cast hrho
  have hsize : (N : ℝ) * (dimR W / rho) ≤ S.card := by
    rw [← mul_div_assoc, div_le_iff₀ hρ, mul_comm (S.card : ℝ)]
    unfold dimR
    exact_mod_cast hsupp W hW.1 S hz
  have hlower := sampleLower hW.1 w S hw hS hsize
  have hbudget := hW.budget.trans hcost
  rw [hrank] at hbudget
  have hMin : d*((rho:ℝ)-dimR W) ≤ P/(b:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hb : 0<(b:ℝ))).mpr
    unfold dimR
    linarith
  have hAll : allOwnerMean133 (tupleRank (n:=n) D W) ≤ d^n*dimR W := by
    unfold allOwnerMean133
    have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
    apply (div_le_iff₀ (pow_pos hbR n)).mpr
    exact (hW.ordered hd.le n).trans_eq (mul_comm _ _)
  exact fortyEight_sample_exit133 hb hn (tupleRank D W) (fun _ => dimR_nonneg _)
    hd (by exact_mod_cast hrho) hgap hlower hAll hMin

#print axioms supported_code_mixed_necessary135
end
end RectangularH3.FortyEight
