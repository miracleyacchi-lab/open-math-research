import CoreFanCrossSeed240
import CoreFanRosterGlue234

/-! Common exit for generated local packets. Numerical proofs deliver
an exact complex witness, which is read on the fixed canonical pivot
and reopened as the actual finite-dispatch predicate. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.SmallWide.RepChart153
open scoped BigOperators
noncomputable section

theorem fan_cross_seed_open241 {p k n H m G : ℕ}
    (X : Fin (p*n-H) → Fin p → ℂ) (Y : Fin (p*n-H) → Fin n → ℂ)
    (XT : Fin (p*m-G) → Fin p → ℂ) (YT : Fin (p*m-G) → Fin m → ℂ)
    (W : Matrix (Fin p × Fin m) (Fin G) ℂ)
    (hP : ∀ hG : G ≤ p*m,
      (pivotLeft (fun l ij => XT l ij.1 * YT l ij.2) (fanCanonicalPivot234 p m G hG)).det ≠ 0)
    (hW : W.mulVecLin.range =
      (Matrix.of (fun l (ij : Fin p × Fin m) => XT l ij.1 * YT l ij.2)).mulVecLin.ker)
    (hR : Function.Injective (coreOrderedMatrix151 (k := k) X Y (fun i j d => W (i,j) d) 0).mulVec) :
    fanCrossGate234 p k n H m G := by
  intro hG
  let e := fanCanonicalPivot234 p m G hG
  let w := coreMarks226 XT YT
  let C := (coreMarkFrame226 e).map (eval w)
  let D : Matrix (Fin (p*m-G)) (Fin p × Fin m) ℂ := fun l ij => XT l ij.1 * YT l ij.2
  have hE : C = rawKernelFrame D e := by
    change (rawKernelFrame coreMarkRows226 e).map (eval w) = _
    rw [rawKernelFrame_map (eval w) coreMarkRows226 e]
    rw [show coreMarkRows226.map (eval w) = D from core_mark_rows_eval226 XT YT]
  have hC : Function.Injective C.mulVec ∧ C.mulVecLin.range = W.mulVecLin.range := by
    rw [hE,hW]
    exact rawKernelFrame_exact D e (hP hG)
  have h := fan_cross_seed_rank240 X Y W C hC.2.le hC.1 hR
  apply core_mark_cross_open227 e (Sum.elim (coreMarks226 X Y) w)
  exact h

theorem fan_diag_seed_open241 {p k n H : ℕ}
    (X : Fin (p*n-H) → Fin p → ℂ) (Y : Fin (p*n-H) → Fin n → ℂ)
    (W : Matrix (Fin p × Fin n) (Fin H) ℂ)
    (hP : ∀ hH : H ≤ p*n,
      (pivotLeft (fun l ij => X l ij.1 * Y l ij.2) (fanCanonicalPivot234 p n H hH)).det ≠ 0)
    (hW : W.mulVecLin.range =
      (Matrix.of (fun l (ij : Fin p × Fin n) => X l ij.1 * Y l ij.2)).mulVecLin.ker)
    (hR : Function.Injective (coreOrderedMatrix151 (k := k) X Y
      (fun i j d => W (i,j) d) (orderedExtra157 true id Y W)).mulVec) :
    fanDiagGate234 p k n H := by
  intro hH
  let e := fanCanonicalPivot234 p n H hH
  let w := coreMarks226 X Y
  let C := (coreMarkFrame226 e).map (eval w)
  let D : Matrix (Fin (p*n-H)) (Fin p × Fin n) ℂ := fun l ij => X l ij.1 * Y l ij.2
  have hE : C = rawKernelFrame D e := by
    change (rawKernelFrame coreMarkRows226 e).map (eval w) = _
    rw [rawKernelFrame_map (eval w) coreMarkRows226 e]
    rw [show coreMarkRows226.map (eval w) = D from core_mark_rows_eval226 X Y]
  have hC : Function.Injective C.mulVec ∧ C.mulVecLin.range = W.mulVecLin.range := by
    rw [hE,hW]
    exact rawKernelFrame_exact D e (hP hH)
  have h := core_seed_canonical_rank228 (k := k) X Y W C true hC.2.le hC.1 hR
  apply core_mark_diag_open227 e w
  exact h

#print axioms fan_cross_seed_open241
#print axioms fan_diag_seed_open241
end
end RectangularH3.FortyEight.SmallWide
