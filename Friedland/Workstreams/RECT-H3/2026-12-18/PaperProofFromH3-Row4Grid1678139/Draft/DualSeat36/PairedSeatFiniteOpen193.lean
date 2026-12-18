import TwoTicketShared186
import SplitGeneralReceiverOpen186

namespace RectangularH3.SmallWide.Split186
open Matrix MvPolynomial
noncomputable section

/-- Independent seat witnesses can be combined on one common set of
middle marks. Only determinants and a supplied polynomial gate are
joined; there is no giant block matrix or incompatible choice of
local points. -/
theorem common_square_rank_and_gate {V I K : Type*} [Fintype I]
    [Fintype K] [DecidableEq K]
    (P : I → Matrix K K (MvPolynomial V ℂ)) (G : MvPolynomial V ℂ)
    (hG : G ≠ 0)
    (hP : ∀ i, ∃ p : V → ℂ, Function.Surjective ((P i).map (eval p)).mulVec) :
    ∃ p : V → ℂ, eval p G ≠ 0 ∧
      ∀ i, Function.Surjective ((P i).map (eval p)).mulVec := by
  classical
  have hdet (i : I) : (P i).det ≠ 0 := by
    obtain ⟨p,hs⟩ := hP i
    have hu : IsUnit ((P i).map (eval p)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp hs)
    intro hz
    apply hu.ne_zero
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero]
  let H := G * ∏ i, (P i).det
  have hH : H ≠ 0 := mul_ne_zero hG
    (Finset.prod_ne_zero_iff.mpr fun i _ => hdet i)
  have hex : ∃ p : V → ℂ, eval p H ≠ 0 := by
    by_contra! hz
    apply hH
    exact MvPolynomial.funext fun p => by rw [hz, map_zero]
  obtain ⟨p,hp⟩ := hex
  dsimp only [H] at hp
  rw [map_mul, map_prod] at hp
  refine ⟨p,left_ne_zero_of_mul hp,?_⟩
  intro i
  have hi := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp) i (Finset.mem_univ i)
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply Ne.isUnit
  rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]

#print axioms common_square_rank_and_gate
end
end RectangularH3.SmallWide.Split186
