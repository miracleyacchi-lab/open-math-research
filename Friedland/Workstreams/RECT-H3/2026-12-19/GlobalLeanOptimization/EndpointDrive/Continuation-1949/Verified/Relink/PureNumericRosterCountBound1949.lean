import PureNumericRoster1858
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem pure_roster_count_bound1949 {a b c r : ℕ}
    (h : PureNumericRoster1858 a b c r) : 7*r+2*a ≤ 4*(a*b) := by
  have hrow (i : Fin a) :
      4*(h.M i + h.M (finRotate a i)) + 2 ≤ h.M i + 4*b := by
    let j := h.d i
    let s : {u : Fin a // h.d u=j} := ⟨i,rfl⟩
    let u := (h.cls j).symm s
    have he : (h.cls j u).val=i := congrArg Subtype.val ((h.cls j).apply_symm_apply s)
    have hlow := h.hminS j u
    rw [he] at hlow
    have hn := h.hn j
    have hna := h.hna j
    have hdiv : 1 ≤ (a+h.n j-1)/h.n j := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < h.n j)).2
      simpa only [Nat.one_mul] using (show h.n j ≤ a+h.n j-1 by omega)
    have hm : 2*(2*(h.w j+1)-1) ≤ h.M i :=
      (Nat.mul_le_mul_right _ (show 2 ≤ (a+h.n j-1)/h.n j+1 by omega)).trans hlow
    have hf : b ≤ h.M i + h.M (finRotate a i) := by
      simpa only [Equiv.symm_apply_apply,Nat.add_comm] using h.full (finRotate a i)
    have hw : h.w j = h.M i + h.M (finRotate a i)-b := h.weights i
    omega
  have hrot : (∑ i : Fin a, h.M (finRotate a i)) = r := by
    calc
      _ = ∑ i : Fin a, h.M i :=
        Fintype.sum_equiv (finRotate a) _ _ (fun _ => rfl)
      _ = r := h.hR
  have hsum : (∑ i : Fin a, (4*(h.M i + h.M (finRotate a i)) + 2)) ≤
      ∑ i : Fin a, (h.M i + 4*b) :=
    Finset.sum_le_sum (fun i _ => hrow i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,h.hR,hrot] at hsum
  omega

#print axioms pure_roster_count_bound1949
end RectangularH3.EarlyTransport46
