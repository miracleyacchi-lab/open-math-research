import G29Block01ReducedBase
import ProjectedLift

namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem projected_selected {K P Q A C : Type*} [Field K]
    [Fintype A] [Fintype C] (m : Matrix P (A ⊕ C) K)
    (proj : (P → K) →ₗ[K] (Q → K)) (c : C → K) :
    proj (m.mulVec (Sum.elim (0 : A → K) c)) =
      (Matrix.of fun q j => proj (fun p => m p (.inr j)) q).mulVec c := by
  have ha : m.mulVec (Sum.elim (0 : A → K) c) =
      ∑ j, c j • fun p : P => m p (.inr j) := by
    funext p
    rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [ha,map_sum]
  funext q
  rw [Matrix.mulVec_apply_eq_sum]
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem projected_of_selected01 (c : Fin 2208 → F01) :
    proj01 (modLiteral01.mulVec (Sum.elim (0 : Arm01 → F01) c)) =
      reducedMod01.mulVec c :=
  projected_selected modLiteral01 proj01 c

/-- Uses the proved fixed ownership kernel. Only the reduced finite field
certificate remains an input; this is not the unconditional endpoint. -/
theorem block01_surjective_of_checked_reduced
    (hred : Function.Surjective reducedMod01.mulVec) :
    Function.Surjective (wideBlock classify (0 : Fin 38) rows01 rawX01 rawY01).mulVec := by
  apply block01_surjective_of_literal_mod
  refine RectangularH3.surjective_of_projected_and_kernel
    modLiteral01.mulVecLin proj01 ?_ ?_
  · intro q
    obtain ⟨c,hc⟩ := hred q
    exact ⟨Sum.elim 0 c,(projected_of_selected01 c).trans hc⟩
  · intro T hT
    exact ⟨ownedArmCoeffs T,hker01 T hT⟩

#print axioms block01_surjective_of_checked_reduced
end
end RectangularH3.External.G29
