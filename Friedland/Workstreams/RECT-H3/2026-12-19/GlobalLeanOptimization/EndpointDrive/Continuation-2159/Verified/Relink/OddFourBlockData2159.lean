import ThirdPurePlanOfGroupedNext
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RectangularH3.EarlyTransport46.OddFourBlock2159
open scoped BigOperators

def parts {h : ℕ} (i : Fin (h*4)) : Fin h × Fin 4 := finProdFinEquiv.symm i
def loc {h : ℕ} (i : Fin (h*4)) : Fin 4 := (parts i).2

def U (i : Fin 4) : ℕ := if i.val = 0 then 0 else 1
def D (i : Fin 4) : Fin 2 := if i.val=1 ∨ i.val=2 then 1 else 0

def A0 (h m : ℕ) (i g : Fin 4) : ℕ :=
  if i.val=0 ∧ g.val=3 then m else
  if i.val=3 ∧ g.val=2 then m+1 else
  if i.val=1 ∧ g.val=0 then m+1 else
  if i.val=2 ∧ g.val=0 then h else
  if i.val=2 ∧ g.val=1 then m+1-h else 0

def Q0 (h m : ℕ) (j : Fin 2) (g : Fin 4) : ℕ :=
  if j.val=0 then (if g.val=2 then m+1 else if g.val=3 then m else 0)
  else (if g.val=0 then m+1+h else if g.val=1 then m+1-h else 0)

def A {h : ℕ} (m : ℕ) (i g : Fin (h*4)) : ℕ :=
  if (parts i).1=(parts g).1 then A0 h m (loc i) (loc g) else 0

private theorem block_sum {h : ℕ} (q : Fin h) (f : Fin 4 → ℕ) :
    (∑ i : Fin (h*4), if (parts i).1=q then f (loc i) else 0) = ∑ i : Fin 4, f i := by
  calc
    _ = ∑ x : Fin h × Fin 4, if x.1=q then f x.2 else 0 :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem rows0 {h m : ℕ} (hm : h≤m+1) (i : Fin 4) :
    (∑ g : Fin 4, A0 h m i g) = m+U i := by
  fin_cases i <;> norm_num [A0,U,Fin.sum_univ_succ]
  all_goals omega

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
theorem cols0 {h m : ℕ} (j : Fin 2) (g : Fin 4) :
    (∑ i : Fin 4, if D i=j then A0 h m i g else 0) = Q0 h m j g := by
  have hd (i : Fin 4) : (D i).val = (if i.val=1 ∨ i.val=2 then 1 else 0 : ℕ) := by
    unfold D
    split <;> rfl
  have he (i : Fin 4) : D i=j ↔ (if i.val=1 ∨ i.val=2 then 1 else 0 : ℕ)=j.val :=
    (Fin.ext_iff).trans (by rw [hd])
  simp_rw [he]
  fin_cases j <;> fin_cases g <;> norm_num [A0,Q0,Fin.sum_univ_succ]

theorem rows {h m : ℕ} (hm : h≤m+1) (i : Fin (h*4)) :
    (∑ g, A m i g) = m+U (loc i) := by
  calc
    _ = ∑ g : Fin (h*4), (if (parts g).1=(parts i).1 then A0 h m (loc i) (loc g) else 0) := by
      apply Finset.sum_congr rfl
      intro g _
      unfold A
      by_cases he : (parts i).1=(parts g).1
      · rw [if_pos he, if_pos he.symm]
      · rw [if_neg he, if_neg (Ne.symm he)]
    _ = _ := (block_sum _ _).trans (rows0 hm (loc i))

theorem cols {h m : ℕ} (j : Fin 2) (g : Fin (h*4)) :
    (∑ i : {i : Fin (h*4) // D (loc i)=j}, A m i.val g) = Q0 h m j (loc g) := by
  have hx : (∑ i : {i : Fin (h*4) // D (loc i)=j}, A m i.val g) =
      ∑ i : Fin (h*4), (if D (loc i)=j then A m i g else 0) := by
    simpa only [Finset.subtype_univ, Finset.sum_filter] using
      (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
        (fun i : Fin (h*4) => A m i g) (p:=fun i => D (loc i)=j))
  rw [hx]
  have hh (i : Fin (h*4)) :
      (if D (loc i)=j then A m i g else 0) =
      if (parts i).1=(parts g).1 then (if D (loc i)=j then A0 h m (loc i) (loc g) else 0) else 0 := by
    unfold A
    split <;> split <;> simp_all
  simp_rw [hh]
  exact (block_sum (parts g).1 (fun q => if D q=j then A0 h m q (loc g) else 0)).trans (cols0 j (loc g))

theorem total {h : ℕ} (m : ℕ) :
    (∑ i : Fin (h*4), (m+U (loc i))) = (h*4)*m+3*h := by
  calc
    _ = ∑ x : Fin h × Fin 4, (m+U x.2) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_succ,U]
      ring

theorem loc_succ {h : ℕ} (hh : 1≤h) (i : Fin (h*4)) :
    loc (finRotate _ i) = loc i + 1 := by
  have : NeZero (h*4) := ⟨by omega⟩
  apply Fin.ext
  change ((finRotate (h*4) i).val % 4) = ((i.val%4+1)%4)
  rw [finRotate_apply, Fin.val_add]
  have hone : (1 : Fin (h*4)).val = 1 :=
    (Fin.val_one' (h*4)).trans (Nat.mod_eq_of_lt (by omega))
  rw [hone]
  have hi := i.isLt
  by_cases h' : i.val+1<h*4
  · rw [Nat.mod_eq_of_lt h']
    omega
  · rw [show i.val+1=h*4 by omega,Nat.mod_self]
    omega

theorem loc_prev {h : ℕ} (hh : 1≤h) (i : Fin (h*4)) :
    loc ((finRotate _).symm i) = loc i - 1 := by
  have hp := loc_succ hh ((finRotate (h*4)).symm i)
  rw [Equiv.apply_symm_apply] at hp
  exact eq_sub_iff_add_eq.mpr hp.symm

theorem a0_legal {h m : ℕ} {i g : Fin 4} (hp : 0<A0 h m i g) :
    i≠g ∧ i+1≠g := by
  fin_cases i <;> fin_cases g <;> norm_num [A0,Fin.ext_iff,Fin.val_add] at *

theorem chunks {h m : ℕ} (hh : 2≤h) (hm : h+1≤m) (i g : Fin (h*4)) :
    A m i g=0 ∨ (D (loc i)).val+1≤A m i g := by
  unfold A
  split
  · generalize loc i = ii
    generalize loc g = gg
    fin_cases ii <;> fin_cases gg <;> norm_num [A0,D] <;> omega
  · exact Or.inl rfl

theorem legal {h m : ℕ} (hh : 1≤h) (i g : Fin (h*4)) (hp : 0<A m i g) :
    i≠g ∧ finRotate _ i≠g := by
  unfold A at hp
  split at hp
  · have hg := a0_legal hp
    exact ⟨fun e => hg.1 (congrArg loc e),
      fun e => hg.2 ((loc_succ hh i).symm.trans (congrArg loc e))⟩
  · omega

#print axioms rows
#print axioms cols
#print axioms total
#print axioms chunks
#print axioms legal
end RectangularH3.EarlyTransport46.OddFourBlock2159
