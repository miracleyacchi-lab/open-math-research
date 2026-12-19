import Mathlib.Algebra.Field.ZMod
import CoreFanCanonicalFrame222

/-! The same modular receipt that establishes actual ordered rank also
licenses the pivot used for the polynomial target chart. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.SmallWide.RepChart153

private theorem core_pivot_map223 {I N J K : Type*} [Fintype I] [DecidableEq I]
    [CommRing K] (D : Matrix I N ℤ) (e : N ≃ I ⊕ J) (f : ℤ →+* K) :
    (pivotLeft (D.map f) e).det = f (pivotLeft D e).det := by
  rw [RingHom.map_det]
  rfl

theorem core_pivot_nonzero_of_mod223 {I N J : Type*} [Fintype I] [DecidableEq I]
    {r : ℕ} [Fact r.Prime] (D : Matrix I N ℤ) (e : N ≃ I ⊕ J)
    (h : (pivotLeft (D.map (Int.castRingHom (ZMod r))) e).det ≠ 0) :
    (pivotLeft (D.map (Int.castRingHom ℂ)) e).det ≠ 0 := by
  rw [core_pivot_map223 D e (Int.castRingHom (ZMod r))] at h
  rw [core_pivot_map223 D e (Int.castRingHom ℂ)]
  intro hz
  have hh : (pivotLeft D e).det = 0 :=
    (Int.cast_injective (α := ℂ)) (hz.trans (map_zero (Int.castRingHom ℂ)).symm)
  exact h (by simp [hh])

#print axioms core_pivot_nonzero_of_mod223
end RectangularH3.FortyEight.SmallWide
