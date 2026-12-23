import EarlyActiveGate0338
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46.EvenT5
open scoped BigOperators

/-- The exact owner excess: q alternating 2's in the first 2q positions,
and 1 at every other original label. -/
def U (a q : ℕ) (i : Fin a) : ℕ :=
  if i.val<2*q ∧ i.val%2=0 then 2 else 1

def perm (a q : ℕ) (h : 2*q+1<a) : Fin a ≃ Fin a where
  toFun := fun (i : Fin a) => ⟨if i.val+(2*q+1)<a then i.val+(2*q+1) else i.val+(2*q+1)-a,
    by have hi:=i.isLt; split_ifs <;> omega⟩
  invFun := fun (i : Fin a) => ⟨if (2*q+1) ≤ i.val then i.val-(2*q+1) else i.val+(a-(2*q+1)),
    by have hi:=i.isLt; split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    have hi:=i.isLt
    dsimp
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    have hi:=i.isLt
    dsimp
    split_ifs <;> omega

theorem u_bounds (a q : ℕ) (i : Fin a) : 1≤U a q i ∧ U a q i≤2 := by
  unfold U
  split_ifs <;> omega

private theorem bump_even_sum (q : ℕ) :
    (∑ i : Fin (2*q), if i.val%2=0 then (1:ℕ) else 0)=q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,Fin.sum_univ_add]
    simp only [Fin.val_castAdd,Fin.val_natAdd]
    rw [ih,Fin.sum_univ_two]
    norm_num

theorem u_sum {a q : ℕ} (h : 2*q≤a) : (∑ i : Fin a,U a q i)=a+q := by
  have hv (i : Fin a) : U a q i=1+(if i.val<2*q ∧ i.val%2=0 then 1 else 0) := by
    unfold U
    split_ifs <;> decide
  simp_rw [hv,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one]
  congr 1
  rw [show a=2*q+(a-2*q) by omega,Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  simp only [show ∀ i : Fin (2*q), i.val<2*q from fun i=>i.isLt,true_and,bump_even_sum]
  simp only [show ∀ i : Fin (a-2*q), ¬2*q+i.val<2*q from fun _=>by omega,false_and,if_false]
  simp

private theorem next_val {a : ℕ} (ha : 2≤a) (i : Fin a) :
    (finRotate a i).val = if i.val+1<a then i.val+1 else 0 := by
  let _ : NeZero a := ⟨by omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<a by omega)]
  split_ifs with hi
  · exact Nat.mod_eq_of_lt hi
  · have hi' := i.isLt
    rw [show i.val+1=a by omega,Nat.mod_self]

/-- Exactly 2q high-width donors: prefix 0,…,2q−2 and the cyclic last. -/
theorem u_pair {a q : ℕ} (hq : 1≤q) (ha : 2*q+2≤a) (i : Fin a) :
    U a q i+U a q (finRotate a i)=
      if i.val<2*q-1 ∨ i.val+1=a then 3 else 2 := by
  have hi:=i.isLt
  unfold U
  rw [next_val (by omega)]
  split_ifs <;> omega

/-- Low preceding pairs occur exactly at receivers g≥2q. -/
theorem u_prev {a q : ℕ} (hq : 1≤q) (ha : 2*q+2≤a) (g : Fin a) :
    U a q g+U a q ((finRotate a).symm g)=
      if g.val<2*q then 3 else 2 := by
  let p := (finRotate a).symm g
  have hn := next_val (a:=a) (by omega) p
  rw [show finRotate a p=g by exact Equiv.apply_symm_apply _ _] at hn
  have hi:=p.isLt
  have hp' : (p.val<2*q-1 ∨ p.val+1=a) ↔ g.val<2*q := by
    split_ifs at hn <;> omega
  have h := u_pair hq ha p
  rw [show finRotate a p=g by exact Equiv.apply_symm_apply _ _] at h
  by_cases hg : g.val<2*q
  · rw [if_pos (hp'.mpr hg)] at h
    rw [if_pos hg]
    simpa only [Nat.add_comm] using h
  · rw [if_neg (fun hp0=>hg (hp'.mp hp0))] at h
    rw [if_neg hg]
    simpa only [Nat.add_comm] using h

/-- Shift 2q+1 is neither an owner self-edge nor its next-overlap edge. -/
theorem legal {a q : ℕ} (hq : 1≤q) (ha : 2*q+2≤a) (i : Fin a) :
    i≠perm a q (by omega) i ∧ finRotate a i≠perm a q (by omega) i := by
  let ρ:=perm a q (by omega)
  have hi:=i.isLt
  have hv : (ρ i).val =
      if i.val+(2*q+1)<a then i.val+(2*q+1) else i.val+(2*q+1)-a := rfl
  constructor
  · intro he
    have he' := congrArg Fin.val he
    change i.val=(ρ i).val at he'
    rw [hv] at he'
    split_ifs at he' <;> omega
  · intro he
    have he' := congrArg Fin.val he
    change (finRotate a i).val=(ρ i).val at he'
    rw [next_val (by omega),hv] at he'
    split_ifs at he' <;> omega

/-- The one permutation supplies every receiver's physical delivery
slope: a low preceding pair receives a high donor and other receivers
require only the universal lower width 2. -/
theorem pay {a q : ℕ} (hq : 1≤q) (ha : 2*q+2≤a) (h4 : a≤4*q) (g : Fin a) :
    5≤U a q g+U a q ((finRotate a).symm g)+
      (U a q ((perm a q (by omega)).symm g)+
        U a q (finRotate a ((perm a q (by omega)).symm g))) := by
  let i := (perm a q (by omega)).symm g
  have hp := u_prev hq ha g
  have hi := u_pair hq ha i
  change 5≤U a q g+U a q ((finRotate a).symm g)+
      (U a q i+U a q (finRotate a i))
  by_cases hg : g.val<2*q
  · rw [if_pos hg] at hp
    split_ifs at hi <;> omega
  · have hv : i.val =
        if 2*q+1≤g.val then g.val-(2*q+1) else g.val+(a-(2*q+1)) := rfl
    have hg' := g.isLt
    have hclass : i.val<2*q-1 ∨ i.val+1=a := by
      split_ifs at hv <;> omega
    rw [if_neg hg] at hp
    rw [if_pos hclass] at hi
    omega

#print axioms u_sum
#print axioms u_pair
#print axioms u_prev
#print axioms legal
#print axioms pay
end RectangularH3.EarlyTransport46.EvenT5
