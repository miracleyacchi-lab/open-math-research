import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

namespace RectangularH3.SmallWide

/-- NINE_TWENTYFOUR §2.1, uniformly in m ≥ M.
F is already scaled by a. C is the actual cyclic antiderivative.
The bounded profile inequality is a hypothesis, not a rank certificate. -/
theorem common_shift {I : Type} [Fintype I] [Nonempty I]
    (a M m O p : ℤ) (d F C : I → ℤ)
    (ha : 0<a) (hm : M≤m)
    (osc : ∀ i j, a*(C i-C j)≤m*(F i-F j)+a*O)
    (profile : ∀ i j, M*(a*d i-F i+F j)≥a*(O+(d i+d j)*p))
    (positive : ∀ i j, 0≤a*d i-F i+F j) :
    ∃ offset : ℤ, ∀ i, d i*p≤C i+offset ∧ C i+offset≤d i*(m-p) := by
  have gap : ∀ i j, C i-C j≤d i*m-(d i+d j)*p := by
    intro i j
    have step := mul_le_mul_of_nonneg_right hm (positive i j)
    have budget := (profile i j).trans step
    have scaled : a*(C i-C j)≤a*(d i*m-(d i+d j)*p) := by
      nlinarith only [budget, osc i j]
    exact le_of_mul_le_mul_left scaled ha
  let lo := fun i => d i*p-C i
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset I) lo
    Finset.univ_nonempty
  refine ⟨lo k, fun i => ⟨?_,?_⟩⟩
  · have hi := hk i (Finset.mem_univ i)
    dsimp [lo] at hi ⊢
    linarith
  · dsimp [lo]
    nlinarith only [gap i k]

end RectangularH3.SmallWide
