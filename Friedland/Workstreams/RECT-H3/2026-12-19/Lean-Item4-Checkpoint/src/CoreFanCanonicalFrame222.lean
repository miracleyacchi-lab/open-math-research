import NearRepRawSource153
import ContactColumns

/-! A fixed pivot for an occurrence produces a polynomial frame in its
original mark coordinates. The chart guard certifies the exact kernel;
no independently chosen quotient coordinates are added to the parameters. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.SmallWide.RepChart153

variable {σ I N J : Type*} [Fintype I] [Fintype N] [Fintype J]
  [DecidableEq I] [DecidableEq J]

theorem core_canonical_frame_open222 (D : Matrix I N (MvPolynomial σ ℂ))
    (e : N ≃ I ⊕ J) (z₀ : σ → ℂ)
    (hp : (pivotLeft (D.map (eval z₀)) e).det ≠ 0) :
    Contact.Generic (fun z : σ → ℂ =>
      Function.Injective ((rawKernelFrame D e).map (eval z)).mulVec ∧
      ((rawKernelFrame D e).map (eval z)).mulVecLin.range =
        (D.map (eval z)).mulVecLin.ker) := by
  let pivot := (pivotLeft D e).det
  have he (z : σ → ℂ) : eval z pivot = (pivotLeft (D.map (eval z)) e).det := by
    change eval z (pivotLeft D e).det = _
    rw [RingHom.map_det]
    rfl
  have hn : pivot ≠ 0 := by
    intro hz
    have h := he z₀
    rw [hz,map_zero] at h
    exact hp h.symm
  refine ⟨pivot, hn,fun z hz => ?_⟩
  rw [he] at hz
  rw [rawKernelFrame_map]
  exact rawKernelFrame_exact _ _ hz

#print axioms core_canonical_frame_open222
end RectangularH3.FortyEight.SmallWide
