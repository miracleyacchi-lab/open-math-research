import ResearchVerification.Friedland.SquareH2.PackedRectangular1009
import ResearchVerification.Friedland.SquareH2.HeadCoreJointLift

namespace ResearchVerification.Friedland.SquareH2.PackedSquareUnit1009
open Matrix PackedRectangular1009

/-- The original integer square is invertible if the checked product is a left inverse modulo 1009. -/
theorem unit_of_product {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (V : Matrix (Fin n) (Fin n) (ZMod 1009))
    (H : V * (A.map (Int.castRingHom (ZMod 1009))) = 1) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by
  have hk (v : Fin n → ℂ) (hv : (A.map (Int.castRingHom ℂ)).mulVec v=0) : v=0 := by
    apply HeadCoreJointLift.complex_kernel A _ v hv
    intro w hw
    change (A.map (Int.castRingHom (ZMod 1009))).mulVec w=0 at hw
    have h := congrArg V.mulVec hw
    rw [Matrix.mulVec_mulVec,H,Matrix.one_mulVec,Matrix.mulVec_zero] at h
    exact h
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (A.map (Int.castRingHom ℂ)).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  ext v
  simp only [LinearMap.mem_ker,Submodule.mem_bot,Matrix.mulVecLin_apply]
  exact ⟨hk v,fun h => by rw [h,Matrix.mulVec_zero]⟩

theorem unit_of_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (V : Matrix (Fin n) (Fin n) (ZMod 1009)) (code : Fin n → ℕ)
    (hc : ∀ i,code i=PackedProduct.packNat (base n)
      (fun j => ((A.map (Int.castRingHom (ZMod 1009))) i j).val))
    (hr : ∀ i,rowCheck (1 : Matrix (Fin n) (Fin n) (ZMod 1009)) V code i) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by
  apply unit_of_product A V
  ext i j
  exact (row_sound (1 : Matrix (Fin n) (Fin n) (ZMod 1009)) V
    (A.map (Int.castRingHom (ZMod 1009))) code hc i (hr i) j).symm

#print axioms unit_of_product
#print axioms unit_of_rows
end ResearchVerification.Friedland.SquareH2.PackedSquareUnit1009
