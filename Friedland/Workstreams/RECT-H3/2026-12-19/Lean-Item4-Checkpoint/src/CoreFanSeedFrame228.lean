import CoreFanOrderedMarkOpen227
import CoreFanCanonicalRank224
import SmallWideCoreStableBulk157

/-! A local small-width test at its literal witness uses its own target
basis. Change that basis to the canonical frame at the same point before
reopening the rank guard. This version covers equal-size source and
target blocks, even though the two mark lists can differ off diagonal. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.SmallWide.RepChart153
open scoped BigOperators
variable {p k n R q : ℕ}

theorem core_seed_canonical_rank228
    (x : Fin R → Fin p → ℂ) (y : Fin R → Fin n → ℂ)
    (F C : Matrix (Fin p × Fin n) (Fin q) ℂ) (same : Bool)
    (hr : C.mulVecLin.range ≤ F.mulVecLin.range)
    (hC : Function.Injective C.mulVec)
    (hF : Function.Injective (coreOrderedMatrix151 (k := k) x y
      (fun i j d => F (i,j) d) (orderedExtra157 same id y F)).mulVec) :
    Function.Injective (coreOrderedMatrix151 (k := k) x y
      (fun i j d => C (i,j) d) (orderedExtra157 same id y C)).mulVec := by
  let make (Q : Matrix (Fin p × Fin n) (Fin q) ℂ) :
      Blocks149 (fun _ : Bool => n) (fun _ => q) (fun _ => R) p :=
    ⟨fun l => x l.2,fun _ => y,fun _ i j d => Q (i,j) d⟩
  let g := false
  let h := !same
  have he (Q : Matrix (Fin p × Fin n) (Fin q) ℂ) :
      actualCoreOrderedMatrix151 (k := k) (make Q) g h =
        coreOrderedMatrix151 x y (fun i j d => Q (i,j) d) (orderedExtra157 same id y Q) := by
    cases same
    · rfl
    · rfl
  have ht (Q : Matrix (Fin p × Fin n) (Fin q) ℂ) :
      orderedFrame220 (make Q) h = Q := rfl
  have hf : Function.Injective (actualCoreOrderedMatrix151 (k := k) (make F) g h).mulVec :=
    by rwa [he]
  have hc := ordered_rank_context_frame224 (make F) (make C) g h rfl rfl
    (by simpa only [ht] using hr) (by simpa only [ht] using hC) hf
  rwa [he] at hc

#print axioms core_seed_canonical_rank228
end RectangularH3.FortyEight.SmallWide
