import AxisGraphRemainder

namespace RectangularH3.AxisGraph
open scoped BigOperators

/-- Exact natural row budget for half-remainder periods: full 2m+1 marks
use two rows, a remainder of at most m uses one, and any surplus rows
are harmless padding in the final Gale consumer. -/
theorem half_remainder_period_budget1338 {r h m : ℕ}
    (hbudget : 2*r≤(2*m+1)*h) :
    ∃ q : ℕ, ∃ w k : Fin q→ℕ, (∑ t,w t=r) ∧ (∑ t,k t=h) ∧
      ∀ t,w t=0 ∨ (w t≤m ∧ 1≤k t) ∨ (w t≤2*m+1 ∧ 2≤k t) := by
  let n := 2*m+1
  change 2*r≤n*h at hbudget
  let Q := r/n
  let rem := r%n
  have hn : 0<n := by dsimp [n]; omega
  have hr : n*Q+rem=r := by
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div r n)
  have hrem : rem<n := Nat.mod_lt _ hn
  have h2 : n*(2*Q)≤n*h := by
    calc
      _ ≤ n*(2*Q)+2*rem := Nat.le_add_right _ _
      _ = 2*r := by rw [←hr]; ring
      _ ≤ _ := hbudget
  have hQ : 2*Q≤h := (Nat.mul_le_mul_left_iff hn).mp h2
  have hr2 : 2*rem≤n*(h-2*Q) := by
    have he : n*(h-2*Q)+n*(2*Q)=n*h := by
      rw [←Nat.mul_add,Nat.sub_add_cancel hQ]
    have he' : 2*r=n*(2*Q)+2*rem := by rw [←hr]; ring
    rw [he'] at hbudget
    omega
  let κ := if rem=0 then 0 else if rem≤m then 1 else 2
  have hk : κ≤h-2*Q := by
    by_cases he : rem=0
    · simp [κ,he]
    · by_cases hs : rem≤m
      · simp [κ,he,hs]
        by_contra! ht
        have hzero : h-2*Q=0 := by omega
        rw [hzero,mul_zero] at hr2
        omega
      · simp [κ,he,hs]
        by_contra! ht
        have hp : n*(h-2*Q)≤n := by
          simpa only [mul_one] using Nat.mul_le_mul_left n (show h-2*Q≤1 by omega)
        have hp' : 2*rem≤2*m+1 := hr2.trans hp
        omega
  let extra := h-(2*Q+κ)
  have hsumκ : 2*Q+(κ+extra)=h := by dsimp [extra]; omega
  let w (i : Fin (Q+1)) := if i.val<Q then n else rem
  let k (i : Fin (Q+1)) := if i.val<Q then 2 else κ+extra
  refine ⟨Q+1,w,k,?_,?_,?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp [w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    simpa only [Nat.mul_comm Q n] using hr
  · rw [Fin.sum_univ_castSucc]
    simp [k,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  · intro i
    by_cases hi : i.val<Q
    · right;right
      simp [w,k,hi,n]
    · by_cases h0 : rem=0
      · left
        simp [w,hi,h0]
      · by_cases hs : rem≤m
        · right;left
          simp [w,k,hi,κ,h0,hs]
        · right;right
          have hn' : rem≤2*m+1 := by dsimp [n] at hrem; omega
          simp [w,k,hi,κ,h0,hs,hn']
#print axioms half_remainder_period_budget1338
end RectangularH3.AxisGraph
