import A4TwinLabels
import CenteredCauchy

/-! In a receiver bucket (u,w), the ordinary rows and their lambda
counterparts kill the first pair.  In each relation d the opposite slice
(d,1-w) supplies the missing column through an ordinary Cauchy matrix.
The slope of the spare cancels out because its voice and the receiving
voice are both zero on this specialized chart. -/
namespace RectangularH3.OneSided.Twin
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

abbrev Quad (T : Type*) := Fin 2 × Fin 2 × T

def flip (w : Fin 2) := if w=0 then (1 : Fin 2) else 0
theorem flip_ne (w : Fin 2) : flip w ≠ w := by fin_cases w <;> decide

def qY (w : Fin 2) (j : Quad T) : Quad T → ℂ :=
  if j.2.1 = flip w then pAxis (1,j.1,j.2.2)
  else pAxis (0,0,j.2.2) + pAxis (0,1,j.2.2)

def qV (w : Fin 2) (j : Option (Quad T)) : ℂ :=
  j.elim 0 (fun r => if r.2.1 = flip w then 1 else 0)

def qParam (w : Fin 2) : SharedVar (Quad T) → ℂ :=
  Sum.elim (fun jp => qY w jp.1 jp.2) (qV w)

theorem q_pair (u w : Fin 2) (i : T) (f lam : Quad T → ℂ) (hl : Function.Injective lam)
    (h₀ : markFirst (mask Prod.fst u (qParam w)) (some (u,w,i)) f=0)
    (h₁ : markSecond (mask Prod.fst u (qParam w)) lam (some (u,w,i)) f=0) :
    f (0,0,i)=0 ∧ f (0,1,i)=0 := by
  have h : sharedRel (mask Prod.fst u (qParam (T:=T) w)) (some (u,w,i)) =
      pAxis (0,0,i) + pAxis (0,1,i) := by
    rw [mask_some,if_pos rfl]
    change qY w (u,w,i) = _
    exact if_neg (Ne.symm (flip_ne w))
  have hx : f (0,0,i) + f (0,1,i) = 0 := by
    simpa [markFirst,h,sharedDot,pAxis,add_mul,ite_mul,Finset.sum_add_distrib] using h₀
  have hy : lam (0,0,i) * f (0,0,i) + lam (0,1,i) * f (0,1,i) = 0 := by
    simpa [markSecond,h,sharedDot,pAxis,mul_add,add_mul,mul_ite,ite_mul,
      Finset.sum_add_distrib] using h₁
  apply pair_kernel _ hx hy
  intro he
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun p : Quad T => p.2.1) (hl he))

theorem q_transfer (d u w : Fin 2) (i : T) (f : Quad T → ℂ) (s : Option (Quad T) → ℂ) :
    markThird (mask Prod.fst d (qParam w)) s (some (u,w,i)) f =
      ∑ j : T, f (1,d,j) / (-s (some (u,w,i)) + s (some (d,flip w,j))) := by
  have hr : sharedV (mask Prod.fst d (qParam (T:=T) w)) (some (u,w,i)) = 0 := by
    change qV w (some (u,w,i)) = 0
    exact if_neg (Ne.symm (flip_ne w))
  have hn : sharedV (mask Prod.fst d (qParam (T:=T) w)) none = 0 := rfl
  unfold markThird
  rw [Fintype.sum_option,hr,hn,sub_self,zero_div,zero_mul,zero_add]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single (flip w)]
    · apply Finset.sum_congr rfl
      intro j _
      have h : sharedRel (mask Prod.fst d (qParam (T:=T) w)) (some (d,flip w,j)) =
          pAxis (1,d,j) := by
        rw [mask_some,if_pos rfl]
        change qY w (d,flip w,j) = _
        exact if_pos rfl
      have hv : sharedV (mask Prod.fst d (qParam (T:=T) w)) (some (d,flip w,j)) = 1 :=
        if_pos rfl
      rw [h,hv,sub_zero]
      simp [sharedDot,pAxis,div_eq_mul_inv,sub_eq_add_neg,mul_comm,add_comm]
    · intro w' _ hw
      apply Finset.sum_eq_zero
      intro j _
      have hv : sharedV (mask Prod.fst d (qParam (T:=T) w)) (some (d,w',j)) = 0 :=
        if_neg hw
      rw [hv,sub_self,zero_div,zero_mul]
    · simp
  · intro d' _ hd
    apply Finset.sum_eq_zero
    rintro ⟨w',j⟩ _
    rw [mask_some,if_neg hd]
    simp [sharedDot]
  · simp

#print axioms q_pair
#print axioms q_transfer
end
end RectangularH3.OneSided.Twin
