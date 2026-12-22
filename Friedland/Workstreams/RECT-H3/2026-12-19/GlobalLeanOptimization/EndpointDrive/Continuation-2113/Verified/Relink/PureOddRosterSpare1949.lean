import PureRosterCycle1949
import ConstantPureDemandSpare1858
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
theorem pure_odd_single_class_already_spare1949 {a b c r : ℕ}
    (h : PureNumericRoster1858 a b c r) (hk : h.k=1) (haodd : a%2=1)
    (hbc : 2≤b+c) : Packet.Multi.Spare.Slice a b c r := by
  obtain ⟨m,hm⟩ := pure_odd_single_class_constant1949 h hk haodd
  have ha := h.ha
  let i₀ : Fin a := ⟨0,by omega⟩
  let j : Fin h.k := h.d i₀
  have hj (i : Fin a) : h.d i=j := by
    apply Fin.ext
    have hp := (h.d i).isLt
    have hq := j.isLt
    omega
  let f : {i : Fin a // h.d i=j} ≃ Fin a := {
    toFun u := u.val
    invFun i := ⟨i,hj i⟩
    left_inv u := Subtype.ext rfl
    right_inv _ := rfl }
  have hn : h.n j=a := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((h.cls j).trans f)
  have hr : r=a*m := by
    have hh := h.hR
    simpa only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using hh.symm
  have hqt : (∑ i, h.Q j i) = a*m := by
    have hh := (h.balance j).symm
    simpa only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,hn] using hh
  have hcompare : (∑ i : Fin a, h.Q j i) ≤ ∑ _i : Fin a, m := by
    rw [hqt]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,le_refl]
  obtain ⟨g,_,hg⟩ := Finset.exists_le_of_sum_le ⟨i₀,Finset.mem_univ _⟩ hcompare
  have hsingle : (∑ k : Fin h.k, h.w k*h.Q k g)=h.w j*h.Q j g := by
    apply Finset.sum_eq_single j
    · intro k _ hk'
      exfalso
      exact hk' (Fin.ext (by have h1 := k.isLt; have h2 := j.isLt; omega))
    · simp
  have hb : m≤b := by simpa only [hm] using h.bm g
  have hf : b≤2*m := by simpa only [hm,two_mul] using h.full g
  have hc : 2*m≤c := by
    have hh : 2*m<c := by simpa only [hm,two_mul] using h.ct g
    omega
  have hrr : 2*m≤r := by
    rw [hr]
    exact Nat.mul_le_mul_right m (by omega)
  have hw : h.w j=2*m-b := by
    simpa only [hj,hm,two_mul] using h.weights g
  have hx := h.hX g
  rw [h.hR,hsingle,hw] at hx
  simp only [hm,← two_mul] at hx
  rw [show r-m-m=r-2*m by omega] at hx
  exact constant_pure_demand_spare1858 (by omega) hr hb hf hc hrr hbc
    (hx.trans (by exact_mod_cast Nat.mul_le_mul_left (2*m-b) hg))
#print axioms pure_odd_single_class_already_spare1949
end RectangularH3.EarlyTransport46
