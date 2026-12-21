import X2CoreLocatedStripes0134
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Connections to the literal receiver coordinates (second × third).
(78) is the actual span of the evaluated leading and secondary columns.
The remaining leading-quotient rank is an explicit original input. -/
namespace RectangularH3.X2

open TensorProduct
variable {k I J : Type*} [Field k] [Fintype J] [DecidableEq J]

private def receiverFlip0134 : (J → I → k) ≃ₗ[k] (I × J → k) where
  toFun x p := x p.2 p.1
  invFun x j i := x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def actualReceiverEquiv0134 :
    ((I → k) ⊗[k] (J → k)) ≃ₗ[k] (I × J → k) :=
  TensorProduct.piScalarRight k k (I → k) J ≪≫ₗ receiverFlip0134

@[simp] theorem actual_receiver_tmul_0134 (x : I → k) (z : J → k) (ij : I × J) :
    actualReceiverEquiv0134 (x ⊗ₜ[k] z) ij = x ij.1 * z ij.2 := by
  change (TensorProduct.piScalarRight k k (I → k) J (x ⊗ₜ[k] z)) ij.2 ij.1 = _
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  simp [smul_eq_mul, mul_comm]

theorem actual_core_78_rank_0134 {A C : Type*} {L : A → Type*}
    [Fintype C] [Fintype A] [∀ a,Fintype (L a)]
    (x : ∀ a, L a → I → k) (z : A → J → k) (u : C → I × J → k)
    (T : Submodule k ((I → k) ⊗[k] (J → k)))
    (hz : LinearIndependent k z) (hx : ∀ a, LinearIndependent k (x a))
    (hfoot : ∀ a l, x a l ⊗ₜ[k] z a ∈ T)
    (hLead : LinearIndependent k (T.mkQ ∘ actualReceiverEquiv0134.symm ∘ u)) :
    let H₀ := Submodule.span k (Set.range
      (Sum.elim (fun w : Sigma L => fun ij : I × J => x w.1 w.2 ij.1 * z w.1 ij.2) u))
    Module.finrank k H₀ = Fintype.card (Sigma L) + Fintype.card C := by
  classical
  let lead := actualReceiverEquiv0134.symm ∘ u
  let g : Sigma L ⊕ C → (I × J → k) :=
    Sum.elim (fun w => fun ij => x w.1 w.2 ij.1 * z w.1 ij.2) u
  have hlin := leading_and_secondary_core_independent_0134 z x lead T hz hx hfoot hLead
  have he : actualReceiverEquiv0134 ∘
      Sum.elim (fun w : Sigma L => x w.1 w.2 ⊗ₜ[k] z w.1) lead = g := by
    funext j
    cases j with
    | inl w =>
        funext ij
        exact actual_receiver_tmul_0134 (x w.1 w.2) (z w.1) ij
    | inr w => exact LinearEquiv.apply_symm_apply _ _
  have hg : LinearIndependent k g := by
    rw [← he]
    exact hlin.map' actualReceiverEquiv0134.toLinearMap (LinearMap.ker_eq_bot.mpr actualReceiverEquiv0134.injective)
  change Module.finrank k (Submodule.span k (Set.range g)) = _
  rw [finrank_span_eq_card hg, Fintype.card_sum]

#print axioms actual_receiver_tmul_0134
#print axioms actual_core_78_rank_0134
end RectangularH3.X2
