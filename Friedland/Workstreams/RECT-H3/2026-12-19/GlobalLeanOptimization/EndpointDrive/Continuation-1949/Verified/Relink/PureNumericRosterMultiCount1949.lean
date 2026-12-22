import PureNumericRoster1858
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem pure_roster_class_lt_axis1949 {a b c r : ℕ}
    (h : PureNumericRoster1858 a b c r) (hk : 2≤h.k) (j : Fin h.k) : h.n j < a := by
  classical
  let j' : Fin h.k := ⟨if j.val=0 then 1 else 0,by split <;> omega⟩
  have hd : j' ≠ j := by
    intro he
    have hv := congrArg Fin.val he
    change (if j.val=0 then 1 else 0)=j.val at hv
    split at hv <;> omega
  let u : Fin (h.n j') := ⟨0,by have := h.hn j'; omega⟩
  let ii := h.cls j' u
  have hn : ¬ h.d ii.val = j := fun e => hd (ii.property.symm.trans e)
  have hc := Fintype.card_subtype_lt (p:=fun i : Fin a => h.d i=j) hn
  simpa only [Fintype.card_fin] using (Fintype.card_congr (h.cls j)).trans_lt hc

theorem pure_roster_multiclass_count_bound1949 {a b c r : ℕ}
    (h : PureNumericRoster1858 a b c r) (hk : 2≤h.k) : 11*r+3*a ≤ 6*(a*b) := by
  have hrow (i : Fin a) :
      6*(h.M i + h.M (finRotate a i)) + 3 ≤ h.M i + 6*b := by
    let j := h.d i
    let s : {u : Fin a // h.d u=j} := ⟨i,rfl⟩
    let u := (h.cls j).symm s
    have he : (h.cls j u).val=i := congrArg Subtype.val ((h.cls j).apply_symm_apply s)
    have hlow := h.hminS j u
    rw [he] at hlow
    have hn := h.hn j
    have hna := pure_roster_class_lt_axis1949 h hk j
    have hdiv : 2 ≤ (a+h.n j-1)/h.n j := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < h.n j)).2
      omega
    have hm : 3*(2*(h.w j+1)-1) ≤ h.M i :=
      (Nat.mul_le_mul_right _ (show 3 ≤ (a+h.n j-1)/h.n j+1 by omega)).trans hlow
    have hf : b ≤ h.M i + h.M (finRotate a i) := by
      simpa only [Equiv.symm_apply_apply,Nat.add_comm] using h.full (finRotate a i)
    have hw : h.w j = h.M i + h.M (finRotate a i)-b := h.weights i
    omega
  have hrot : (∑ i : Fin a, h.M (finRotate a i)) = r := by
    calc
      _ = ∑ i : Fin a, h.M i :=
        Fintype.sum_equiv (finRotate a) _ _ (fun _ => rfl)
      _ = r := h.hR
  have hsum : (∑ i : Fin a, (6*(h.M i + h.M (finRotate a i)) + 3)) ≤
      ∑ i : Fin a, (h.M i + 6*b) :=
    Finset.sum_le_sum (fun i _ => hrow i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,h.hR,hrot] at hsum
  omega

#print axioms pure_roster_multiclass_count_bound1949
end RectangularH3.EarlyTransport46
