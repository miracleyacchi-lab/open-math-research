import X2PhysicalCoreRank0134

/-! Dimension in the quotient by the very same evaluated (78) columns.
This consumes the leading-quotient rank and still does not supply it. -/
namespace RectangularH3.X2

open TensorProduct
variable {k I J : Type*} [Field k] [Fintype I] [Fintype J] [DecidableEq J]

theorem actual_core_78_quotient_0203
    {A C : Type*} {F : A → Type*} [Fintype A] [Fintype C] [∀ a,Fintype (F a)]
    (x : ∀ a, F a → I → k) (z : A → J → k) (u : C → I × J → k)
    (T : Submodule k ((I → k) ⊗[k] (J → k)))
    (hz : LinearIndependent k z) (hx : ∀ a, LinearIndependent k (x a))
    (hfoot : ∀ a l, x a l ⊗ₜ[k] z a ∈ T)
    (hLead : LinearIndependent k (T.mkQ ∘ actualReceiverEquiv0134.symm ∘ u))
    (δ : ℕ) (h78 : Fintype.card (Sigma F) + Fintype.card C + δ =
      Fintype.card I * Fintype.card J) :
    let H := Submodule.span k (Set.range
      (Sum.elim (fun w : Sigma F => fun ij : I × J => x w.1 w.2 ij.1 * z w.1 ij.2) u))
    Module.finrank k ((I × J → k) ⧸ H) = δ := by
  let H := Submodule.span k (Set.range
    (Sum.elim (fun w : Sigma F => fun ij : I × J => x w.1 w.2 ij.1 * z w.1 ij.2) u))
  change Module.finrank k ((I × J → k) ⧸ H) = δ
  have hH : Module.finrank k H = Fintype.card (Sigma F) + Fintype.card C :=
    actual_core_78_rank_0134 x z u T hz hx hfoot hLead
  have hq := H.finrank_quotient_add_finrank
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod, hH] at hq
  rw [Nat.add_comm] at hq
  exact Nat.add_left_cancel (hq.trans h78.symm)

#print axioms actual_core_78_quotient_0203
end RectangularH3.X2
