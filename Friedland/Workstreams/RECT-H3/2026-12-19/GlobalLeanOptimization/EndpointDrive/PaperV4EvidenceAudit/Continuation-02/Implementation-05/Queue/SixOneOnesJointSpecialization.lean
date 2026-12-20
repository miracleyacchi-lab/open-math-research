import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.FirstAxes.SixOne
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {R J : Type*} [Fintype R] [Fintype J]

/-- Odd owner: after the common sum row take coordinate rows at all but
one label, and distribute those rows between the two receivers. -/
def literalOddRemainder (e : J ≃ R ⊕ Unit) : (J → ℂ) →ₗ[ℂ] R → ℂ where
  toFun x i := x (e.symm (.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem literalOddRemainder_onto_zero_sum (e : J ≃ R ⊕ Unit) (u : R → ℂ) :
    ∃ x : J → ℂ, (∑ i,x i)=0 ∧ literalOddRemainder e x=u := by
  let x : J → ℂ := fun i => (e i).elim u (fun _ => -∑ k,u k)
  refine ⟨x,?_,?_⟩
  · rw [← e.symm.sum_comp x,Fintype.sum_sum_type]
    simp [x]
  · funext i
    simp [literalOddRemainder,x]

theorem literalOddRemainder_zero_kernel (e : J ≃ R ⊕ Unit)
    (x : J → ℂ) (hx : ∑ i,x i=0) (h : literalOddRemainder e x=0) : x=0 := by
  have hl (i : R) : x (e.symm (.inl i))=0 := congrFun h i
  rw [← e.symm.sum_comp x,Fintype.sum_sum_type] at hx
  simp only [hl,Finset.sum_const_zero,zero_add,Fintype.sum_unique] at hx
  funext i
  obtain ⟨i,rfl⟩ := e.symm.surjective i
  exact Sum.rec hl (fun u => by cases u; exact hx) i

/-- Even owner: remove a nonzero W coordinate and one balancing coordinate.
Each remaining row is cleared by a multiple of that same pivot coordinate. -/
def literalEvenRemainder (e : J ≃ R ⊕ Bool) (W : J → ℂ) : (J → ℂ) →ₗ[ℂ] R → ℂ where
  toFun x i := x (e.symm (.inl i)) -
    W (e.symm (.inl i))/W (e.symm (.inr false))*x (e.symm (.inr false))
  map_add' x y := by ext; simp; ring
  map_smul' a x := by ext; simp; ring

theorem literalEvenRemainder_onto_zero_sum
    (e : J ≃ R ⊕ Bool) (W : J → ℂ) (u : R → ℂ) :
    ∃ x : J → ℂ, (∑ i,x i)=0 ∧ literalEvenRemainder e W x=u := by
  let x : J → ℂ := fun i => (e i).elim u (fun q => if q then -∑ k,u k else 0)
  refine ⟨x,?_,?_⟩
  · rw [← e.symm.sum_comp x,Fintype.sum_sum_type]
    simp [x]
  · funext i
    simp [literalEvenRemainder,x]

theorem literalEvenRemainder_zero_kernel (e : J ≃ R ⊕ Bool) (W : J → ℂ)
    (hW : W (e.symm (.inr false)) ≠ 0) (hWs : ∑ i,W i=0)
    (x : J → ℂ) (hx : ∑ i,x i=0) :
    literalEvenRemainder e W x=0 ↔ ∃ α : ℂ, x=α • W := by
  let p := e.symm (.inr false)
  let q := e.symm (.inr true)
  constructor
  · intro hz
    let α := x p / W p
    have hp : x p=α*W p := (div_mul_cancel₀ _ hW).symm
    have hl (i : R) : x (e.symm (.inl i))=α*W (e.symm (.inl i)) := by
      have hi := congrFun hz i
      change x (e.symm (.inl i)) - W (e.symm (.inl i))/W p*x p=0 at hi
      rw [sub_eq_zero.mp hi,div_eq_mul_inv,show α=x p/W p from rfl,div_eq_mul_inv]
      ring
    rw [← e.symm.sum_comp x,Fintype.sum_sum_type] at hx
    rw [← e.symm.sum_comp W,Fintype.sum_sum_type] at hWs
    have hx' : (∑ i,x (e.symm (.inl i))) + (x q+x p)=0 := by
      simpa [p,q,Fintype.sum_bool,add_comm] using hx
    have hWs' : (∑ i,W (e.symm (.inl i))) + (W q+W p)=0 := by
      simpa [p,q,Fintype.sum_bool,add_comm] using hWs
    have hq : x q=α*W q := by
      have htarget := congrArg (α*·) hWs'
      simp only [mul_add,mul_zero] at htarget
      rw [show (∑ i,x (e.symm (.inl i))) = α * ∑ i,W (e.symm (.inl i)) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => hl i),hp] at hx'
      linear_combination hx' - htarget
    refine ⟨α,?_⟩
    funext i
    obtain ⟨i,rfl⟩ := e.symm.surjective i
    cases i with
    | inl r => exact hl r
    | inr b => cases b; exact hp; exact hq
  · rintro ⟨α,rfl⟩
    ext r
    change α * W (e.symm (.inl r)) -
      W (e.symm (.inl r)) / W p * (α * W p) = 0
    field_simp [show W p ≠ 0 from hW]
    <;> ring

omit [Fintype R] in
theorem literalEvenRemainder_placement (e : J ≃ R ⊕ Bool) (W : J → ℂ) (hW : W≠0) :
    ∃ e' : J ≃ R ⊕ Bool, W (e'.symm (.inr false))≠0 := by
  classical
  have ⟨j,hj⟩ : ∃ j,W j≠0 := by
    by_contra! h
    exact hW (funext h)
  refine ⟨(Equiv.swap j (e.symm (.inr false))).trans e,?_⟩
  change W ((Equiv.swap j (e.symm (.inr false))).symm (e.symm (.inr false)))≠0
  simpa using hj

end
end RectangularH3.FirstAxes.SixOne
