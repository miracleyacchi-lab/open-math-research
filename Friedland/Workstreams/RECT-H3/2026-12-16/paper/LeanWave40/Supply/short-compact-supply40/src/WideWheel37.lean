import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Diagonalizing an actual rank-one pencil into a single cyclic shift.
The nodes are distinct b-th roots, hence the coefficient argument is
invertible without a general-position premise. -/
namespace RectangularH3.Wide29.Pulse
open scoped BigOperators
noncomputable section
variable {b : ℕ}

def root (t : Fin b) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I / b)) ^ t.val

theorem root_inj (hb : 0<b) : Function.Injective (@root b) := by
  intro u v e
  exact Fin.ext ((Complex.isPrimitiveRoot_exp b hb.ne').pow_inj u.isLt v.isLt e)

theorem root_pow (t : Fin b) (hb : 0<b) : root t^b=1 := by
  unfold root
  rw [←pow_mul,Nat.mul_comm,pow_mul,(Complex.isPrimitiveRoot_exp b hb.ne').pow_eq_one,one_pow]

theorem root_rot (t i : Fin b) : root t ^ (finRotate b i).val = root t * root t ^ i.val := by
  cases b with
  | zero => exact Fin.elim0 t
  | succ k =>
    rw [coe_finRotate,←pow_succ']
    by_cases hi : i=Fin.last k
    · rw [if_pos hi,hi,Fin.val_last,pow_zero,root_pow t (by omega)]
    · rw [if_neg hi]

theorem shift (hb : 0<b) (f g : Fin b → ℂ)
    (h : ∀ t : Fin b, ∑ i, (f i-g i*root t)*root t^i.val=0) :
    ∀ i : Fin b, f (finRotate b i)=g i := by
  let v : Fin b → ℂ := fun i => f i-g ((finRotate b).symm i)
  have hh (t : Fin b) : ∑ i, v i*root t^i.val=0 := by
    have e : ∑ i, g ((finRotate b).symm i)*root t^i.val=
        ∑ i, g i*root t*root t^i.val := by
      rw [←Equiv.sum_comp (finRotate b) (fun i => g ((finRotate b).symm i)*root t^i.val)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Equiv.symm_apply_apply,root_rot,mul_assoc]
    have h₀ := h t
    simp only [v,sub_mul,Finset.sum_sub_distrib,e] at h₀ ⊢
    exact h₀
  have hv := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (root_inj hb) hh
  intro i
  have H := congrFun hv (finRotate b i)
  simp only [v,Equiv.symm_apply_apply,Pi.zero_apply] at H
  exact sub_eq_zero.mp H

#print axioms root_inj
#print axioms root_pow
#print axioms shift
end
end RectangularH3.Wide29.Pulse
