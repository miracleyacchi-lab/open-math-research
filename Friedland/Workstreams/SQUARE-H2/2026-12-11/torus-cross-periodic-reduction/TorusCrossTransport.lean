import Mathlib

/-! Candidate generic transport for the retained torus cross sectors.
This is not an active module, and has not yet been compiled. -/
namespace ResearchVerification.Friedland.SquareH2.TorusCrossTransport

open Matrix
open scoped BigOperators

theorem scaled_unit {n : ℕ} {K : Type} [Field K]
    (A B : Matrix (Fin n) (Fin n) K) (d : Fin n → K)
    (hd : ∀ j, d j ≠ 0) (he : ∀ i j, A i j = B i j * d j)
    (hB : IsUnit B) : IsUnit A := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_bot, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    have h : B.mulVec (fun j => d j * v j) = 0 := by
      funext i
      calc
        B.mulVec (fun j => d j * v j) i = A.mulVec v i := by
          unfold Matrix.mulVec dotProduct
          apply Finset.sum_congr rfl
          intro j _
          change B i j * (d j * v j) = A i j * v j
          rw [he i j, mul_assoc]
        _ = 0 := congrFun hv i
    have hz : (fun j => d j * v j) = 0 := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr hB
      rw [h, Matrix.mulVec_zero]
    funext j
    exact (mul_eq_zero.mp (congrFun hz j)).resolve_left (hd j)
  · intro hv
    rw [hv, Matrix.mulVec_zero]

theorem complex_unit_of_mod {n p : ℕ} [Fact (Nat.Prime p)]
    (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsUnit (A.map (Int.castRingHom (ZMod p)))) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by
  have hdet : (A.map (Int.castRingHom (ZMod p))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have hA : A.det ≠ 0 := by
    intro he
    apply hdet
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, he, map_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  change (A.det : ℂ) ≠ 0
  exact_mod_cast hA

#print axioms scaled_unit
#print axioms complex_unit_of_mod

end ResearchVerification.Friedland.SquareH2.TorusCrossTransport
