import EarlyLeafBudget90

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open EarlyResidue47

theorem first_zero_sum_cap91 (d : Nat→ℤ) (H : ℤ) (hd : ∀ i, d i ≤ H)
    (h0 : d 0 = 0) (n : Nat) :
    (∑ i ∈ Finset.range n, d i) ≤ ((n-1 : Nat) : ℤ)*H := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using (le_of_eq h0)
    | succ n =>
      rw [Finset.sum_range_succ]
      have hs := add_le_add ih (hd (n+1))
      have hr : (((n+1-1 : Nat) : ℤ)*H)+H = (((n+1+1-1 : Nat) : ℤ)*H) := by
        simp only [Nat.add_sub_cancel,Int.natCast_succ,add_mul,one_mul]
      exact hs.trans_eq hr

/-- All the pre-paid labels cost at most H(a+n−1), the exact open-path
edge count plus the complementary leaf count. -/
theorem physical_paid_cap91 {n a : Nat} (hn : 1≤n) (hna : n≤a)
    (paired : Fin n ↪ Fin a)
    [DecidablePred (fun j : Fin a => j∈Set.range paired)]
    (leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a))
    (Q : Fin a→ℤ) (e : Nat→ℤ) {P : ℤ} (hP : 0<P) (h0 : e 0 = 0)
    (hc : ∀ k, e k=0 ∨ (P≤e k ∧ e k≤2*P-1)) :
    (∑ i : Fin n, (leafDebit (fun g => (leaves g).1)
      (fun g => charge P (Q g.val)) i + (e (2*i.val)+e (2*i.val+1)))) ≤
      ((a+n-1 : Nat) : ℤ)*(2*P-1) := by
  classical
  let G := {g : Fin a // g∉Set.range paired}
  have hG : Fintype.card G=a-n := by
    dsimp [G]
    rw [Fintype.card_subtype_compl, Fintype.card_range]
    simp
  let H := 2*P-1
  have hH : 0≤H := by dsimp [H]; omega
  have hb (k : Nat) : e k≤H := by
    rcases hc k with h|h
    · rw [h]
      exact hH
    · exact h.2
  have hleaf : (∑ g : G, charge P (Q g.val)) ≤ ((a-n : Nat) : ℤ)*H := by
    calc
      _ ≤ ∑ _g : G, H := by
        apply Finset.sum_le_sum
        intro g hg
        rcases charge_range hP (Q g.val) with h|h
        · rw [h]
          exact hH
        · exact h.2
      _ = _ := by simp [hG]
  have heven : (∑ i : Fin n, e (2*i.val)) ≤ ((n-1 : Nat) : ℤ)*H := by
    rw [Fin.sum_univ_eq_sum_range (fun i => e (2*i)) n]
    exact first_zero_sum_cap91 _ H (fun i => hb _) (by simpa using h0) n
  have hodd : (∑ i : Fin n, e (2*i.val+1)) ≤ (n : ℤ)*H := by
    calc
      _ ≤ ∑ _i : Fin n, H := Finset.sum_le_sum (fun i _ => hb _)
      _ = _ := by simp
  have hh : ((a-n : Nat) : ℤ)+((n-1 : Nat) : ℤ)+(n : ℤ)=((a+n-1 : Nat) : ℤ) := by omega
  rw [Finset.sum_add_distrib,sum_leafDebit,Finset.sum_add_distrib]
  calc
    _ ≤ ((a-n : Nat) : ℤ)*H + (((n-1 : Nat) : ℤ)*H+(n : ℤ)*H) :=
      add_le_add hleaf (add_le_add heven hodd)
    _ = _ := by
      change _ = ((a+n-1 : Nat) : ℤ)*H
      rw [← hh,add_mul,add_mul,add_assoc]

#print axioms physical_paid_cap91
end RectangularH3.EarlyTransport46
