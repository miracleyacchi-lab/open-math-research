import PureNumericRoster1858
import Mathlib.Algebra.Order.Floor.Div
namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

theorem quota_fin_interval_sum1949 (a : ℕ) :
    ∀ (l u : Fin a → ℕ) (T : ℕ),
      (∀ i, l i ≤ u i) → (∑ i, l i) ≤ T → T ≤ (∑ i, u i) →
      ∃ q : Fin a → ℕ, (∀ i, l i ≤ q i ∧ q i ≤ u i) ∧ (∑ i, q i) = T := by
  induction a with
  | zero =>
    intro l u T _ _ hu
    have hT : T = 0 := by simpa only [Fin.sum_univ_zero,Nat.le_zero] using hu
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,by rw [Fin.sum_univ_zero,hT]⟩
  | succ a ih =>
    intro l u T hbox hl hu
    rw [Fin.sum_univ_succ] at hl hu
    let x := max (l 0) (T - ∑ i : Fin a, u i.succ)
    have hhead := hbox 0
    have hx0 : l 0 ≤ x := le_max_left _ _
    have hx1 : x ≤ u 0 := by dsimp [x]; omega
    have hxT : x ≤ T := by dsimp [x]; omega
    have htailL : (∑ i : Fin a, l i.succ) ≤ T-x := by
      have ht : (∑ i : Fin a, l i.succ) ≤ ∑ i : Fin a, u i.succ :=
        Finset.sum_le_sum (fun i _ => hbox i.succ)
      dsimp [x]
      omega
    have htailU : T-x ≤ (∑ i : Fin a, u i.succ) := by dsimp [x]; omega
    obtain ⟨q,hq,hqT⟩ := ih (fun i => l i.succ) (fun i => u i.succ) (T-x)
      (fun i => hbox i.succ) htailL htailU
    refine ⟨Fin.cases x q, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hx0,hx1⟩
      · exact hq
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero,Fin.cases_succ,hqT]
      omega

theorem quota_capacity_box1949 (w g t q C : ℕ) (ht : 0<t) (hg : g≤C) :
    g+(w+1)*((q+t-1)/t) ≤ C ↔ q ≤ ((C-g)/(w+1))*t := by
  have hw : 0<w+1 := by omega
  constructor
  · intro h
    have h' : ((q+t-1)/t)*(w+1) ≤ C-g := by rw [Nat.mul_comm]; omega
    have h'' := (Nat.le_div_iff_mul_le hw).2 h'
    have hh : (q+t-1)/t < (C-g)/(w+1)+1 := by omega
    have he := (Nat.div_lt_iff_lt_mul ht).1 hh
    rw [Nat.add_mul,Nat.one_mul] at he
    omega
  · intro h
    have hh : q+t-1 < ((C-g)/(w+1)+1)*t := by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have h' : (q+t-1)/t ≤ (C-g)/(w+1) := by
      have hp := (Nat.div_lt_iff_lt_mul ht).2 hh
      omega
    have h'' := (Nat.le_div_iff_mul_le hw).1 h'
    rw [Nat.mul_comm] at h''
    omega

theorem quota_demand_box1949 (w q X : ℕ) (D : ℤ) (hw : 0<w) :
    D ≤ ((X+w*q : ℕ) : ℤ) ↔ (D-(X:ℤ)).toNat ⌈/⌉ w ≤ q := by
  rw [ceilDiv_le_iff_le_mul hw]
  push_cast
  omega

#print axioms quota_fin_interval_sum1949
#print axioms quota_capacity_box1949
#print axioms quota_demand_box1949
end RectangularH3.EarlyTransport46
