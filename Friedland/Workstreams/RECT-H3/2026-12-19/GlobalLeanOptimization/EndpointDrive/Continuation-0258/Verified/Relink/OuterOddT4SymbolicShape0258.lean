import OuterOddT4Shape2333
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace RectangularH3.EarlyTransport46.OuterOddT4
open scoped BigOperators

private theorem sum_alt0258 (k x y : ℕ) :
    (∑ i : Fin (2*k), if i.val%2=0 then x else y)=k*(x+y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega, Fin.sum_univ_add]
    simp only [Fin.val_castAdd,Fin.val_natAdd]
    change (∑ i : Fin (2*k), if i.val%2=0 then x else y) +
      (∑ i : Fin 2, if (2*k+i.val)%2=0 then x else y) = (k+1)*(x+y)
    rw [ih,Fin.sum_univ_two]
    have h0 : (2*k+0)%2=0 := by omega
    have h1 : ¬(2*k+1)%2=0 := by omega
    change k*(x+y)+((if (2*k+0)%2=0 then x else y)+(if (2*k+1)%2=0 then x else y))=_
    rw [if_pos h0,if_neg h1,Nat.add_mul,Nat.one_mul]

private theorem rot_val0258 {h : ℕ} (hh : 1≤h) (i : Fin (A h)) :
    (finRotate (A h) i).val=(i.val+1)%(A h) := by
  let _ : NeZero (A h) := ⟨by unfold A; omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<A h by unfold A;omega)]

private theorem Y_bound0258 (h : ℕ) (i : Fin (A h)) : Y h i≤3 := by
  unfold Y
  split_ifs <;> omega

private theorem Y_next0258 {h : ℕ} (hh : 1≤h) (i : Fin (A h)) :
    Y h i+Y h (finRotate (A h) i)=1+w (D h i) := by
  have hi := i.isLt
  unfold Y D w
  rw [rot_val0258 hh]
  by_cases ht : i.val+1<A h
  · rw [Nat.mod_eq_of_lt ht]
    unfold A at hi ht
    split_ifs <;> omega
  · have he : i.val+1=A h := by omega
    rw [he,Nat.mod_self]
    unfold A at hi he
    split_ifs <;> omega

private theorem Y_prev0258 {h : ℕ} (hh : 1≤h) (g : Fin (A h)) :
    let V:=Y h ((finRotate (A h)).symm g)
    if 1≤g.val ∧ g.val≤h then Y h g+V=2 else Y h g+V=4 ∧ 1≤Y h g := by
  let i:=(finRotate (A h)).symm g
  have hg : finRotate (A h) i=g := Equiv.apply_symm_apply _ _
  have hv := rot_val0258 hh i
  rw [hg] at hv
  have hi := i.isLt
  have hg' : i.val<h ↔ 1≤g.val ∧ g.val≤h := by
    by_cases hlt : i.val+1<A h
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have he : i.val+1=A h := by omega
      rw [he,Nat.mod_self] at hv
      unfold A at hi he
      omega
  have hyp := Y_next0258 hh i
  rw [hg] at hyp
  change if 1≤g.val ∧ g.val≤h then Y h g+Y h i=2 else Y h g+Y h i=4 ∧ 1≤Y h g
  by_cases hP : i.val<h
  · rw [if_pos (hg'.mp hP)]
    have hb : 1+w (D h i)=2 := by simp [D,w,hP]
    omega
  · rw [if_neg (fun hq=>hP (hg'.mpr hq))]
    constructor
    · have hb : 1+w (D h i)=4 := by simp [D,w,hP]
      omega
    · have hn : ¬(1≤g.val ∧ g.val≤h) := fun hq=>hP (hg'.mpr hq)
      unfold Y
      split_ifs <;> omega

private theorem D_zero0258 {h : ℕ} (g : Fin (A h)) : D h g=0 ↔ g.val<h := by
  unfold D
  split_ifs <;> simp_all

private theorem D_one0258 {h : ℕ} (g : Fin (A h)) : D h g=1 ↔ h≤g.val := by
  unfold D
  split_ifs <;> simp_all

private def lowerClass0258 (h : ℕ) : Fin h ≃ {i : Fin (A h) // D h i=0} where
  toFun i := ⟨⟨i.val,by unfold A; have := i.isLt; omega⟩,(D_zero0258 _).2 i.isLt⟩
  invFun g := ⟨g.val.val,(D_zero0258 _).1 g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def upperClass0258 (h : ℕ) : Fin (h+1) ≃ {i : Fin (A h) // D h i=1} where
  toFun i := ⟨⟨i.val+h,by unfold A; have := i.isLt; omega⟩,(D_one0258 _).2 (by change h ≤ i.val + h; omega)⟩
  invFun g := ⟨g.val.val-h,by have := g.val.isLt;unfold A at this;omega⟩
  left_inv i := by apply Fin.ext; change i.val+h-h=i.val; omega
  right_inv g := by
    apply Subtype.ext
    apply Fin.ext
    change g.val.val-h+h=g.val.val
    exact Nat.sub_add_cancel ((D_one0258 _).1 g.property)

private theorem sum_left0258 (h : ℕ) :
    (∑ i : Fin h, if h%2=0 then if i.val%2=0 then 2 else 0 else 1)=h := by
  by_cases he : h%2=0
  · simp only [if_pos he]
    have hk : h=2*(h/2) := by omega
    have hs := sum_alt0258 (h/2) 2 0
    simp only [Nat.add_zero] at hs
    conv_lhs => rw [hk]
    rw [hs]
    omega
  · simp [he]

private theorem sum_right0258 (h : ℕ) :
    (∑ i : Fin (h+1), if h%2=0 then 2 else if i.val%2=0 then 1 else 3)=2*(h+1) := by
  by_cases he : h%2=0
  · simp [he,Nat.mul_comm]
  · simp only [if_neg he]
    have hk : h+1=2*((h+1)/2) := by omega
    have hs := sum_alt0258 ((h+1)/2) 1 3
    norm_num at hs
    conv_lhs => rw [hk]
    rw [hs]
    omega

private theorem sum_class_zero0258 (h : ℕ) :
    (∑ i : {g : Fin (A h) // D h g=0}, Y h i.val)=h := by
  calc
    _ = ∑ i : Fin h, Y h (lowerClass0258 h i).val :=
      (Fintype.sum_equiv (lowerClass0258 h) _ _ (fun _=>rfl)).symm
    _ = _ := by
      have hp (i:Fin h) : Y h (lowerClass0258 h i).val =
          if h%2=0 then if i.val%2=0 then 2 else 0 else 1 := by
        change (if h%2=0 then (if i.val<h then if i.val%2=0 then 2 else 0 else 2)
          else (if i.val<h then 1 else if (i.val-h)%2=0 then 1 else 3))=_
        simp [i.isLt]
      simp_rw [hp]
      exact sum_left0258 h

private theorem sum_class_one0258 (h : ℕ) :
    (∑ i : {g : Fin (A h) // D h g=1}, Y h i.val)=2*(h+1) := by
  calc
    _ = ∑ i : Fin (h+1), Y h (upperClass0258 h i).val :=
      (Fintype.sum_equiv (upperClass0258 h) _ _ (fun _=>rfl)).symm
    _ = _ := by
      have hp (i:Fin (h+1)) : Y h (upperClass0258 h i).val =
          if h%2=0 then 2 else if i.val%2=0 then 1 else 3 := by
        change (if h%2=0 then (if i.val+h<h then if (i.val+h)%2=0 then 2 else 0 else 2)
          else (if i.val+h<h then 1 else if (i.val+h-h)%2=0 then 1 else 3))=_
        simp only [if_neg (show ¬i.val+h<h by omega),show i.val+h-h=i.val by omega]
      simp_rw [hp]
      exact sum_right0258 h

private theorem Y_total0258 (h : ℕ) : (∑ i : Fin (A h), Y h i)=3*h+2 := by
  have hu : ∀ i : Fin (A h), D h i=0 ∨ D h i=1 := by
    intro i
    by_cases hp : i.val<h
    · exact Or.inl ((D_zero0258 _).2 hp)
    · exact Or.inr ((D_one0258 _).2 (by omega))
  have hf (i : Fin (A h)) :
      Y h i=(if D h i=0 then Y h i else 0)+(if D h i=1 then Y h i else 0) := by
    rcases hu i with hi|hi <;> simp [hi]
  have hz := sum_class_zero0258 h
  have ho := sum_class_one0258 h
  rw [←Finset.subtype_univ (fun i : Fin (A h)=>D h i=0),
    Finset.sum_subtype_eq_sum_filter (Y h),Finset.sum_filter] at hz
  rw [←Finset.subtype_univ (fun i : Fin (A h)=>D h i=1),
    Finset.sum_subtype_eq_sum_filter (Y h),Finset.sum_filter] at ho
  calc
    _ = ∑ i : Fin (A h), ((if D h i=0 then Y h i else 0)+(if D h i=1 then Y h i else 0)) :=
      Finset.sum_congr rfl fun i _ => hf i
    _ = _ := by rw [Finset.sum_add_distrib,hz,ho];omega

theorem outer_odd_t4_shape_symbolic0258 {h : ℕ} (hh : 1≤h) : Shape h := by
  refine ⟨Y_bound0258 h,Y_next0258 hh,Y_prev0258 hh,Y_total0258 h,?_⟩
  intro j
  fin_cases j
  · exact ⟨(Fintype.card_congr (lowerClass0258 h)).symm.trans (Fintype.card_fin h),sum_class_zero0258 h⟩
  · exact ⟨(Fintype.card_congr (upperClass0258 h)).symm.trans (Fintype.card_fin (h+1)),sum_class_one0258 h⟩

noncomputable def classEquivSymbolic0258 (h : ℕ) (hh : 1≤h) (j : Fin 2) :
    Fin (n h j) ≃ {i : Fin (A h) // D h i=j} :=
  (Fintype.equivFinOfCardEq ((outer_odd_t4_shape_symbolic0258 hh).2.2.2.2 j).1).symm

#print axioms outer_odd_t4_shape_symbolic0258
end RectangularH3.EarlyTransport46.OuterOddT4
