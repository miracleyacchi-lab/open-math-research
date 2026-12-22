import PureQuotaInterval1949
namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

theorem quota_fixed_class_feasible_iff1949 {a : ℕ} (w Qmax T : ℕ)
    (K C t X : Fin a → ℕ) (D : Fin a → ℤ) (ht : ∀ i, 0<t i) :
    let lo := fun i => max (2*(2*(w+1)-1))
      (if w=0 then 0 else ((D i-(X i:ℤ)).toNat ⌈/⌉ w))
    let up := fun i => min Qmax (((C i-K i)/(w+1))*t i)
    (∃ q : Fin a → ℕ, (∑ i, q i) = T ∧ ∀ i,
      2*(2*(w+1)-1) ≤ q i ∧ q i ≤ Qmax ∧
        K i+(w+1)*((q i+t i-1)/t i) ≤ C i ∧
        D i ≤ ((X i+w*q i : ℕ) : ℤ)) ↔
    (∀ i, K i ≤ C i) ∧ (w=0 → ∀ i, D i ≤ (X i:ℤ)) ∧
      (∀ i, lo i ≤ up i) ∧ (∑ i, lo i) ≤ T ∧ T ≤ (∑ i, up i) := by
  intro lo up
  constructor
  · rintro ⟨q,hq,h⟩
    have hK (i : Fin a) : K i≤C i := by have hh := (h i).2.2.1; omega
    have hW : w=0 → ∀ i, D i≤(X i:ℤ) := by
      intro hw i
      simpa only [hw,zero_mul,add_zero] using (h i).2.2.2
    have hL (i : Fin a) : lo i ≤ q i := by
      change max _ _ ≤ q i
      apply max_le (h i).1
      by_cases hw : w=0
      · rw [if_pos hw]
        exact Nat.zero_le _
      · rw [if_neg hw]
        exact (quota_demand_box1949 w (q i) (X i) (D i) (Nat.pos_of_ne_zero hw)).mp (h i).2.2.2
    have hU (i : Fin a) : q i ≤ up i := by
      change q i ≤ min _ _
      exact le_min (h i).2.1 ((quota_capacity_box1949 w (K i) (t i) (q i) (C i) (ht i) (hK i)).mp (h i).2.2.1)
    refine ⟨hK,hW,fun i => (hL i).trans (hU i), ?_, ?_⟩
    · rw [← hq]
      exact Finset.sum_le_sum (fun i _ => hL i)
    · rw [← hq]
      exact Finset.sum_le_sum (fun i _ => hU i)
  · rintro ⟨hK,hW,hbox,hL,hU⟩
    obtain ⟨q,hq,hs⟩ := quota_fin_interval_sum1949 a lo up T hbox hL hU
    refine ⟨q,hs,?_⟩
    intro i
    have hl := (hq i).1
    have hu := (hq i).2
    change max (2*(2*(w+1)-1)) (if w=0 then 0 else ((D i-(X i:ℤ)).toNat ⌈/⌉ w)) ≤ q i at hl
    change q i ≤ min Qmax (((C i-K i)/(w+1))*t i) at hu
    refine ⟨(le_max_left _ _).trans hl,hu.trans (min_le_left _ _),
      (quota_capacity_box1949 w (K i) (t i) (q i) (C i) (ht i) (hK i)).mpr
        (hu.trans (min_le_right _ _)), ?_⟩
    by_cases hw : w=0
    · simpa only [hw,zero_mul,add_zero] using hW hw i
    · apply (quota_demand_box1949 w (q i) (X i) (D i) (Nat.pos_of_ne_zero hw)).mpr
      have hp := (le_max_right (2*(2*(w+1)-1))
        (if w=0 then 0 else ((D i-(X i:ℤ)).toNat ⌈/⌉ w))).trans hl
      simpa only [if_neg hw] using hp

#print axioms quota_fixed_class_feasible_iff1949
end RectangularH3.EarlyTransport46
