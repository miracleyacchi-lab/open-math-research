import OddBudgetCanonical2342

namespace RectangularH3.OddBudget2342
open scoped Nat

def minMatching (a b L r : ℕ) : ℕ := (a*b-r) ⌈/⌉ L

/-- Three matching slices require a minimum u (unlike the single plane's
maximum u). The two minimal counts are compatible with all upper budgets. -/
theorem canonical_mixed_budget (a b L n r : ℕ) (hL : 0<L) :
    (∃ t u : ℕ, 3≤t ∧ t%2=1 ∧ t≤a ∧ n*t+3*u≤r ∧
          2*(a*b)≤2*r+t*L ∧ 2*u≤a ∧ a*b≤r+u*L) ↔
    let t := minOwners a b L r
    let u := minMatching a b L r
    t≤a ∧ n*t+3*u≤r ∧ 2*u≤a := by
  let t₀ := minOwners a b L r
  let u₀ := minMatching a b L r
  have ht := oddUp_spec (max 3 ((2*(a*b)-2*r) ⌈/⌉ L))
  change max 3 ((2*(a*b)-2*r) ⌈/⌉ L)≤t₀ ∧ t₀%2=1 ∧
    (∀ j, max 3 ((2*(a*b)-2*r) ⌈/⌉ L)≤j → j%2=1 → t₀≤j) at ht
  have ht₃ : 3≤t₀ := Nat.le_trans (Nat.le_max_left _ _) ht.1
  have hc₀ : 2*(a*b)≤2*r+t₀*L := by
    have he : (2*(a*b)-2*r) ⌈/⌉ L ≤ t₀ :=
      Nat.le_trans (Nat.le_max_right _ _) ht.1
    have hm := (ceilDiv_le_iff_le_mul hL).mp he
    rw [Nat.mul_comm L t₀] at hm
    omega
  have hu₀ : ∀ u, u₀≤u ↔ a*b≤r+u*L := by
    intro u
    change ((a*b-r) ⌈/⌉ L ≤ u) ↔ _
    rw [ceilDiv_le_iff_le_mul hL, Nat.mul_comm L u]
    omega
  change _ ↔ t₀≤a ∧ n*t₀+3*u₀≤r ∧ 2*u₀≤a
  constructor
  · rintro ⟨t,u,ht₁,ho,ha,hmark,hrow,hu,hmatch⟩
    have hb : (2*(a*b)-2*r) ⌈/⌉ L ≤ t := (ceilDiv_le_iff_le_mul hL).mpr (by
      rw [Nat.mul_comm L t]
      omega)
    have hmin : t₀≤t := ht.2.2 _ (Nat.max_le.mpr ⟨ht₁,hb⟩) ho
    have humin : u₀≤u := (hu₀ u).mpr hmatch
    have hcost : n*t₀+3*u₀≤n*t+3*u :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hmin) (Nat.mul_le_mul_left _ humin)
    exact ⟨Nat.le_trans hmin ha,Nat.le_trans hcost hmark,by omega⟩
  · rintro ⟨ha,hm,hu⟩
    exact ⟨t₀,u₀,ht₃,ht.2.1,ha,hm,hc₀,hu,(hu₀ u₀).mp (Nat.le_refl _)⟩

#print axioms canonical_mixed_budget
end RectangularH3.OddBudget2342
