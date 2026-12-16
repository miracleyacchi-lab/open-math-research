import ComboMark
import GConormal
import Mathlib.Tactic.FinCases

namespace RectangularH3.OneSided
open scoped Matrix BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

abbrev MC (T : Type*) := Option (Coord T)
abbrev MJ (T : Type*) := Option (MC T)

def reg (k : Fin 3) (i : T) : MJ T := some (some (k,i))
def extra : MJ T := some none
def spare : MJ T := none
def embedPar (Y : MC T → MC T → ℂ) (voice : MJ T → ℂ) : SharedVar (MC T) → ℂ :=
  Sum.elim (fun jp => Y jp.1 jp.2) voice

omit [DecidableEq T] in
@[simp] theorem embed_rel_some (Y : MC T → MC T → ℂ) (voice : MJ T → ℂ) (j : MC T) :
    sharedRel (embedPar Y voice) (some j) = Y j := rfl

omit [DecidableEq T] in
theorem sum_mj {S : Type*} [AddCommMonoid S] (f : MJ T → S) :
    ∑ j, f j = f spare + (f extra +
      ((∑ i : T, f (reg 0 i)) + (∑ i : T, f (reg 1 i)) + ∑ i : T, f (reg 2 i))) := by
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [spare,extra,reg]

theorem dot_axis (f : MC T → ℂ) (p : MC T) :
    sharedDot (pAxis p) f = f p := by
  classical
  simp [sharedDot,pAxis,ite_mul]

theorem dot_axis_weighted (lam f : MC T → ℂ) (p : MC T) :
    sharedDot (fun q => lam q * pAxis p q) f = lam p * f p := by
  classical
  simp [sharedDot,pAxis,mul_ite,ite_mul]

theorem dot_add_l {P : Type*} [Fintype P] (x y f : P → ℂ) :
    sharedDot (x+y) f = sharedDot x f + sharedDot y f := by
  simp [sharedDot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem dot_neg_l {P : Type*} [Fintype P] (x f : P → ℂ) :
    sharedDot (-x) f = -sharedDot x f := by
  simp [sharedDot,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

theorem dot_sum_l {P S : Type*} [Fintype P] [Fintype S] (x : S → P → ℂ) (f : P → ℂ) :
    sharedDot (∑ s,x s) f = ∑ s, sharedDot (x s) f := by
  simp only [sharedDot,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq T] in
theorem full_spare_row (Y : MC T → MC T → ℂ) (voice : MJ T → ℂ) (f : MC T → ℂ) :
    markFirst (embedPar Y voice) spare f =
      -(sharedDot (Y none) f + ∑ k : Fin 3, ∑ i : T, sharedDot (Y (some (k,i))) f) := by
  have h : sharedRel (embedPar Y voice) spare = -(∑ j,Y j) := by
    funext p
    simp [spare,sharedRel,sharedY,embedPar,Finset.sum_apply]
  rw [markFirst,h]
  rw [dot_neg_l,dot_sum_l,Fintype.sum_option,Fintype.sum_prod_type]

theorem markThird_from_voices {P : Type*} [Fintype P]
    (v : SharedVar P → ℂ) (s : Option P → ℂ) (j : Option P) (f : P → ℂ) :
    markThird v s j f =
      ∑ k, (sharedV v k - sharedV v j) * ((s k - s j)⁻¹ * markFirst v k f) := by
  apply Finset.sum_congr rfl
  intro k _
  rw [div_eq_mul_inv,mul_assoc]
  rfl

theorem ordinary_pair (lam f : MC T → ℂ) (p q : MC T)
    (lamneq : lam p ≠ lam q)
    (h0 : sharedDot (pAxis p + pAxis q) f = 0)
    (h1 : sharedDot (fun r => lam r * (pAxis p + pAxis q) r) f = 0) :
    f p=0 ∧ f q=0 := by
  apply pair_kernel lamneq
  · simpa [dot_add_l,dot_axis] using h0
  · have h : (fun r => lam r * (pAxis p + pAxis q) r) =
        (fun r => lam r * pAxis p r) + (fun r => lam r * pAxis q r) := by
      funext r
      exact mul_add _ _ _
    rw [h] at h1
    rw [dot_add_l,dot_axis_weighted,dot_axis_weighted] at h1
    exact h1

#print axioms full_spare_row
end
end RectangularH3.OneSided
