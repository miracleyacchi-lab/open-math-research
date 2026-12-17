import EarlyLeafBudget90

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- The geometric seat capacity keeps an artificial slot when all
receivers are paired. The actual debit cost is zero in that case. -/
theorem leaf_debit_exact_capacity91 {n a : Nat} (hn : 0<n) (hna : n≤a)
    (paired : Fin n ↪ Fin a)
    [DecidablePred (fun j : Fin a => j ∈ Set.range paired)]
    (leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a))
    (cost : {g : Fin a // g∉Set.range paired} → ℤ)
    (H : ℤ) (hH : 0≤H) (hc : ∀ g, cost g≤H) (i : Fin n) :
    leafDebit (fun g => (leaves g).1) cost i ≤ (((a-1)/n : Nat) : ℤ)*H := by
  classical
  by_cases h : n<a
  · have h' : leafCap n a=(a-1)/n := by
      unfold leafCap
      rw [Nat.sub_add_cancel hna,max_eq_right]
      apply (Nat.le_div_iff_mul_le hn).2
      omega
    have hh := leaf_debit_capacity90 leaves cost H hH hc i
    exact hh.trans_eq (congrArg (fun k : Nat => (k : ℤ)*H) h')
  · have hs : Function.Surjective paired := by
      rw [← Finite.injective_iff_surjective_of_equiv
        (finCongr (show n=a by omega))]
      exact paired.injective
    have he : IsEmpty {g : Fin a // g∉Set.range paired} :=
      ⟨fun g => g.property (hs g.val)⟩
    let _ := he
    have hz : leafDebit (fun g => (leaves g).1) cost i = 0 := by
      simp [leafDebit]
    rw [hz]
    exact Int.mul_nonneg (Int.natCast_nonneg _) hH

#print axioms leaf_debit_exact_capacity91
end RectangularH3.EarlyTransport46
