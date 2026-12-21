import X2PhysicalCoreRank0134

/-! A physical third projection killing the secondary labels is
sufficient to read the leading independence in (78). There is no
need to identify an arbitrary second quotient with the third space. -/
namespace RectangularH3.X2

open TensorProduct
variable {k I J Z : Type*} [Field k] [Fintype J] [DecidableEq J]
  [AddCommGroup Z] [Module k Z]

theorem actual_core_78_rank_of_third_projection_0203
    {A C : Type*} {F : A → Type*} [Fintype A] [Fintype C] [∀ a,Fintype (F a)]
    (x : ∀ a, F a → I → k) (z : A → J → k) (u : C → I × J → k)
    (Q : (J → k) →ₗ[k] Z)
    (hz : LinearIndependent k z) (hx : ∀ a, LinearIndependent k (x a))
    (hQ : ∀ a, Q (z a) = 0)
    (hLead : LinearIndependent k
      (TensorProduct.map (LinearMap.id : (I → k) →ₗ[k] (I → k)) Q ∘
        actualReceiverEquiv0134.symm ∘ u)) :
    let H := Submodule.span k (Set.range
      (Sum.elim (fun w : Sigma F => fun ij : I × J => x w.1 w.2 ij.1 * z w.1 ij.2) u))
    Module.finrank k H = Fintype.card (Sigma F) + Fintype.card C := by
  let P : ((I → k) ⊗[k] (J → k)) →ₗ[k] ((I → k) ⊗[k] Z) :=
    TensorProduct.map LinearMap.id Q
  let T := LinearMap.ker P
  have hfoot : ∀ a l, x a l ⊗ₜ[k] z a ∈ T := by
    intro a l
    change TensorProduct.map (LinearMap.id : (I → k) →ₗ[k] (I → k)) Q (x a l ⊗ₜ[k] z a) = 0
    rw [TensorProduct.map_tmul, hQ, TensorProduct.tmul_zero]
  have hTk : T ≤ LinearMap.ker P := le_rfl
  have hread : ((T.liftQ P hTk) : _ → _) ∘ T.mkQ ∘ actualReceiverEquiv0134.symm ∘ u =
      P ∘ actualReceiverEquiv0134.symm ∘ u := by
    funext c
    change T.liftQ P hTk (T.mkQ (actualReceiverEquiv0134.symm (u c))) =
      P (actualReceiverEquiv0134.symm (u c))
    rfl
  have hl : LinearIndependent k (T.mkQ ∘ actualReceiverEquiv0134.symm ∘ u) := by
    have h : LinearIndependent k
        ((T.liftQ P hTk) ∘ (T.mkQ ∘ actualReceiverEquiv0134.symm ∘ u)) := by
      rw [hread]
      exact hLead
    exact LinearIndependent.of_comp (T.liftQ P hTk) h
  exact actual_core_78_rank_0134 x z u T hz hx hfoot hl

#print axioms actual_core_78_rank_of_third_projection_0203
end RectangularH3.X2
