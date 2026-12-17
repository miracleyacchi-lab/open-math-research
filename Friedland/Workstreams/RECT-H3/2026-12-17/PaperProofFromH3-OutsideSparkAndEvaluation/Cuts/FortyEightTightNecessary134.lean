import FortyEightFrameSupport134
import FortyEightMixedExit133
import FortyEightGrowthIterate
import FortyEightEpsilon134

/-! Obtain the required inequality for every positive trial d by
choosing one actual minimizing code and one actual supported word.
The only lower-bound input is the simultaneous conditional sample
estimate for such words, not a premise about a minimizing v. -/
namespace RectangularH3.FortyEight
open scoped BigOperators Pointwise Matrix
open Module Matrix Submodule
noncomputable section

theorem tight_code_mixed_necessary134 {b n N rho : ℕ}
    (hb : 0<b) (hn : n≤b) (hN : 0<N) (hrho : 0<rho)
    (A : Matrix (Fin N) (Fin rho) ℂ) (hTight : UnitTight A)
    (D : Fin b → Submodule ℂ (Fin N → ℂ)) {T Cost P : ℝ}
    (hcost : colRank D (LinearMap.range A.mulVecLin) ≤ P)
    (sampleLower : ∀ {W : Submodule ℂ (Fin N → ℂ)}, W ≤ LinearMap.range A.mulVecLin →
      ∀ (w : Fin N → ℂ) (S : Finset (Fin N)), w ∈ W →
        (∀ i, i ∈ S ↔ w i ≠ 0) →
        (N : ℝ)*(dimR W/rho) ≤ S.card →
        T*(dimR W/rho)-Cost ≤ ownerSampleMean133 (fun e : OrderedOwners133 n b =>
          tupleRank D W e)) :
    MixedNecessary134 n (rho : ℝ) (distinctProbability133 ℝ n b) T Cost
      (P/((b:ℝ)*rho)) := by
  intro d hd hgap
  let C := LinearMap.range A.mulVecLin
  obtain ⟨W,hW⟩ := exists_minimal D d C
  obtain ⟨w,S,hw,hS,hsize⟩ := exists_balanced_word134 A hTight (by simpa using hN)
    (by simpa using hrho) W hW.1
  have hlower := sampleLower hW.1 w S hw hS (by simpa [dimR] using hsize)
  have hbudget := hW.budget.trans hcost
  have hrank : finrank ℂ C = rho := by
    simpa only [Fintype.card_fin] using (tight_frame_projection A hTight).1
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

#print axioms tight_code_mixed_necessary134
end
end RectangularH3.FortyEight
