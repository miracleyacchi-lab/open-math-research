import OuterOddT4Shape2333
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46.OuterOddT4
open scoped BigOperators

private theorem next_val0711 {h : ℕ} (hh : 12≤h) (i : Fin (A h)) :
    (finRotate (A h) i).val = if i.val+1<A h then i.val+1 else 0 := by
  let _ : NeZero (A h) := ⟨by unfold A; omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<A h by unfold A;omega)]
  split_ifs with hi
  · exact Nat.mod_eq_of_lt hi
  · have hi' := i.isLt
    rw [show i.val+1=A h by omega,Nat.mod_self]

theorem pair0711 {h : ℕ} (hh : 12≤h) (i : Fin (A h)) :
    Y h i+Y h (finRotate (A h) i)=1+w (D h i) := by
  have hi := i.isLt
  unfold Y D w
  rw [next_val0711 hh]
  unfold A at *
  split_ifs <;> omega

theorem prev0711 {h : ℕ} (hh : 12≤h) (g : Fin (A h)) :
    let V:=Y h ((finRotate (A h)).symm g)
    if 1≤g.val ∧ g.val≤h then Y h g+V=2 else Y h g+V=4 ∧ 1≤Y h g := by
  let p := (finRotate (A h)).symm g
  have hn := next_val0711 hh p
  have hp := p.isLt
  rw [show finRotate (A h) p=g by exact Equiv.apply_symm_apply _ _] at hn
  have hp' : p.val<h ↔ 1≤g.val ∧ g.val≤h := by
    unfold A at hp hn
    split_ifs at hn <;> omega
  have hpair := pair0711 hh p
  rw [show finRotate (A h) p=g by exact Equiv.apply_symm_apply _ _] at hpair
  dsimp only
  change if 1≤g.val ∧ g.val≤h then Y h g+Y h p=2 else Y h g+Y h p=4 ∧ 1≤Y h g
  unfold D w at hpair
  by_cases hg : 1≤g.val ∧ g.val≤h
  · have hph := hp'.mpr hg
    rw [if_pos hg]
    rw [if_pos hph] at hpair
    change Y h p+Y h g=2 at hpair
    omega
  · rw [if_neg hg]
    rw [if_neg fun hp0=>hg (hp'.mp hp0)] at hpair
    change Y h p+Y h g=4 at hpair
    refine ⟨by omega,?_⟩
    unfold Y
    split_ifs <;> omega

def cls0_0711 (h : ℕ) : Fin h ≃ {i : Fin (A h) // D h i=0} where
  toFun i := ⟨⟨i.val,by unfold A; have := i.isLt; omega⟩,by
    simp [D,i.isLt]⟩
  invFun g := ⟨g.val.val,by
    have hg := g.property
    unfold D at hg
    split_ifs at hg with hx
    · exact hx
    · exact False.elim ((by decide : (1:Fin 2)≠0) hg)⟩
  left_inv i := by apply Fin.ext; rfl
  right_inv i := by apply Subtype.ext; apply Fin.ext; rfl

def cls1_0711 (h : ℕ) : Fin (h+1) ≃ {i : Fin (A h) // D h i=1} where
  toFun i := ⟨⟨h+i.val,by unfold A; have := i.isLt; omega⟩,by
    have hx : ¬h+i.val<h := by omega
    simp [D,hx]⟩
  invFun g := ⟨g.val.val-h,by have := g.val.isLt; unfold A at *; omega⟩
  left_inv i := by apply Fin.ext; change h+i.val-h=i.val; omega
  right_inv i := by
    apply Subtype.ext; apply Fin.ext
    have hg := i.property
    unfold D at hg
    split_ifs at hg with hx
    · exact False.elim ((by decide : (0:Fin 2)≠1) hg)
    · change h+(i.val.val-h)=i.val.val
      omega

theorem even_sum0711 (k : ℕ) :
    (∑ i : Fin (2*k), if i.val%2=0 then (2:ℕ) else 0)=2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Fin.sum_univ_add]
    simp only [Fin.val_castAdd,Fin.val_natAdd]
    rw [ih,Fin.sum_univ_two]
    norm_num


#print axioms pair0711
#print axioms prev0711
#print axioms even_sum0711
end RectangularH3.EarlyTransport46.OuterOddT4
