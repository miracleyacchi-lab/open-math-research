import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Option

namespace RectangularH3.SmallWide
open scoped BigOperators
variable {K J D : Type*} [Field K] [Fintype J] [Fintype D] [DecidableEq J]

/-- With velocity v=t and diagonal value one, the actual normalized
divided differences are all one, including at a physical selected label. -/
def linearVelocityRows91 (t : J → K) (w : D → J → K) (i : J) :
    Option D → J → K
  | none => fun j => if i=j then 1 else 0
  | some k => fun j => (if i=j then 1 else (t j-t i)/(t j-t i))*w k j

omit [Fintype J] [Fintype D] in
theorem linearVelocityRows_some91 (t : J → K) (ht : Function.Injective t)
    (w : D → J → K) (i : J) (k : D) :
    linearVelocityRows91 t w i (some k) = w k := by
  funext j
  by_cases h : i=j
  · simp [linearVelocityRows91,h]
  · have hn : t j - t i ≠ 0 := sub_ne_zero.mpr (fun ht' => h (ht ht').symm)
    simp [linearVelocityRows91,h,hn]

theorem linearVelocityRows_independent91 (t : J → K) (ht : Function.Injective t)
    (w : D → J → K) (hw : LinearIndependent K w) (hz : ∀ k, ∑ j, w k j = 0)
    (i : J) : LinearIndependent K (linearVelocityRows91 t w i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f h k
  have hx : f none • linearVelocityRows91 t w i none + ∑ d, f (some d) • w d = 0 := by
    simpa only [Fintype.sum_option,linearVelocityRows_some91 t ht] using h
  have h0 := congrArg (fun z : J → K => ∑ j, z j) hx
  simp only [Pi.add_apply,Pi.zero_apply,Finset.sum_add_distrib,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul] at h0
  have hder : (∑ j, ∑ d, f (some d) * w d j) = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,hz]
  have hord : (∑ j, f none * linearVelocityRows91 t w i none j) = f none := by
    simp [linearVelocityRows91, mul_ite]
  rw [hder,hord,add_zero,Finset.sum_const_zero] at h0
  cases k with
  | none => exact h0
  | some d =>
    rw [h0,zero_smul,zero_add] at hx
    exact Fintype.linearIndependent_iff.mp hw (fun d => f (some d)) hx d

#print axioms linearVelocityRows_independent91
end RectangularH3.SmallWide
