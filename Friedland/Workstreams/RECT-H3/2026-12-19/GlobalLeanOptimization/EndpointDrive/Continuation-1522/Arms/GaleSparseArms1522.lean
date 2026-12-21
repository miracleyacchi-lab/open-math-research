import GaleCoordinateComplement1458

namespace RectangularH3.Gale
open Matrix
open scoped BigOperators

variable {A B W Q E : Type*}
  [Fintype A] [Fintype B] [Fintype W] [Fintype Q] [Fintype E]

def supportedFrame1522 (e : Q ⊕ W ≃ B × A) (N : Matrix W E GaleF1422) :
    Matrix (B × A) E GaleF1422 :=
  fun c i => (e.symm c).elim (fun _ => 0) (fun w => N w i)

theorem support_frame_dot1522
    (e : Q ⊕ W ≃ B × A) (N : Matrix W E GaleF1422)
    (f : B × A → GaleF1422) (z : E → GaleF1422) :
    (∑ c : B × A, f c * (supportedFrame1522 e N).mulVec z c) =
    ∑ w : W, f (e (.inr w)) * N.mulVec z w := by
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp [supportedFrame1522, Matrix.mulVec, dotProduct]

variable {R : Type*} [DecidableEq A] [DecidableEq B]

def supportArm1522 (e : Q ⊕ W ≃ B × A) (N : Matrix W E GaleF1422)
    (x : R → A → ℤ) (y : R → B → ℤ) (r : R) :
    Matrix (A ⊕ B) E GaleF1422 :=
  fun row k => ∑ w : W, row.elim
    (fun a => if (e (.inr w)).2 = a then (y r (e (.inr w)).1 : GaleF1422) * N w k else 0)
    (fun b => if (e (.inr w)).1 = b then (x r (e (.inr w)).2 : GaleF1422) * N w k else 0)

theorem support_arm_of_armsZero1522 (e : Q ⊕ W ≃ B × A) (N : Matrix W E GaleF1422)
    (x : R → A → ℤ) (y : R → B → ℤ) (r : R) (z : E → GaleF1422)
    (hz : armsZero1422 x y r (fun b a => (supportedFrame1522 e N).mulVec z (b,a))) :
    (supportArm1522 e N x y r).mulVec z = 0 := by
  funext row
  cases row with
  | inl a =>
      let f := fun c : B × A => if c.2 = a then (y r c.1 : GaleF1422) else 0
      have h := support_frame_dot1522 e N f z
      have hl : (∑ c : B × A, f c * (supportedFrame1522 e N).mulVec z c) = 0 := by
        simpa [f,Fintype.sum_prod_type,ite_mul] using hz.1 a
      have hr : (∑ w : W, f (e (.inr w)) * N.mulVec z w) = 0 := h.symm.trans hl
      simp only [supportArm1522, Sum.elim_inl, Matrix.mulVec, dotProduct, Pi.zero_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simpa only [f, Matrix.mulVec, dotProduct, Finset.mul_sum, ite_mul, zero_mul, mul_assoc] using hr
  | inr b =>
      let f := fun c : B × A => if c.1 = b then (x r c.2 : GaleF1422) else 0
      have h := support_frame_dot1522 e N f z
      have hl : (∑ c : B × A, f c * (supportedFrame1522 e N).mulVec z c) = 0 := by
        simpa [f,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel] using hz.2 b
      have hr : (∑ w : W, f (e (.inr w)) * N.mulVec z w) = 0 := h.symm.trans hl
      simp only [supportArm1522, Sum.elim_inr, Matrix.mulVec, dotProduct, Pi.zero_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simpa only [f, Matrix.mulVec, dotProduct, Finset.mul_sum, ite_mul, zero_mul, mul_assoc] using hr

#print axioms support_frame_dot1522
#print axioms support_arm_of_armsZero1522
end RectangularH3.Gale
