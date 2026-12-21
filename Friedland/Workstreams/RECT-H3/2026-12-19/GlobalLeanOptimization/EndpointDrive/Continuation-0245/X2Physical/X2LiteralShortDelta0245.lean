import X2LiteralShortH00245

namespace RectangularH3.X2
open TensorProduct LinearMap Module Submodule

universe uW
variable {k B C Q Q' T S W WP I J Z : Type*} [Field k]
variable {U UC : Type uW}
variable [Fintype B] [Fintype C] [Fintype T] [Fintype S] [Fintype Q']
  [Fintype W] [Fintype WP] [Fintype U] [Fintype UC]
  [Fintype I] [Fintype J] [DecidableEq J] [AddCommGroup Z] [Module k Z]

/-- Actual H₀ for the retained-bank construction; δ is read by (78)
as a count identity, and is not supplied as an unrelated quotient rank. -/
theorem literal_H0_delta_of_physical_stripes_0245
    (D : LiteralDonor0134 k B (Q ⊕ T) I J) (D' : LiteralDonor0134 k C (Q' ⊕ S) I J)
    (w : W → B → k) (ws : WP → B → k) (s₀ : k) (v : U → C → k) (vc : UC → C → k)
    (third : (J → k) →ₗ[k] Z)
    (hz : LinearIndependent k (secondaryThird0245 D'))
    (hy : ∀ j, LinearIndependent k (secondarySecond0245 D' s₀ v vc j))
    (hkill : ∀ j, third (secondaryThird0245 D' j) = 0)
    (hLead : LinearIndependent k (TensorProduct.map
        (LinearMap.id : (I → k) →ₗ[k] (I → k)) third ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 D w ws))
    (r δ : ℕ) (hT : Fintype.card T ≤ 1) (hr : r ≤ Fintype.card W)
    (hzero : Fintype.card T = 0 → r = 0) (hwp : Fintype.card WP = Fintype.card W-r)
    (h78 : (Fintype.card B+Fintype.card T)*(Fintype.card W+1)-r +
      (Fintype.card Q'*(Fintype.card U+1)+Fintype.card S*(Fintype.card UC+1)) +
      δ = Fintype.card I*Fintype.card J) :
    let H := Submodule.span k (Set.range (literalCoreColumn0134 D D' w ws s₀ v vc))
    finrank k ((I × J → k) ⧸ H) = δ := by
  let H := Submodule.span k (Set.range (literalCoreColumn0134 D D' w ws s₀ v vc))
  have hH : finrank k H =
      (Fintype.card B+Fintype.card T)*(Fintype.card W+1)-r +
      (Fintype.card Q'*(Fintype.card U+1)+Fintype.card S*(Fintype.card UC+1)) := by
    rw [show finrank k H = _ from literal_H0_rank_of_physical_stripes_0245 D D' w ws s₀ v vc third hz hy hkill hLead,
      primary_count_equation78_0134 r hT hr hzero hwp, secondary_card0134]
  have h := H.finrank_quotient_add_finrank
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Fintype.card_prod, hH] at h
  rw [Nat.add_comm] at h
  exact Nat.add_left_cancel (h.trans h78.symm)

end RectangularH3.X2
#print axioms RectangularH3.X2.literal_H0_delta_of_physical_stripes_0245
