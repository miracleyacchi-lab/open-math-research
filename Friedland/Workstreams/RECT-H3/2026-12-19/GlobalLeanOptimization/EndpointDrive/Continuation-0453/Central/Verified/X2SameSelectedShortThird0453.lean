import X2ShortPhysicalThird0245
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.X2
open Module LinearMap TensorProduct
open scoped BigOperators

variable {k B Q T C U J I W WP : Type*} [Field k]
variable [Fintype B] [Fintype Q] [Fintype T] [Fintype U]
variable [Fintype J] [Fintype I] [Fintype W] [DecidableEq J]

/-- Physical third quotient for the short primary branch. The same deleted
labels are first chosen independently, then killed by the quotient of their
actual span. The retained-family witness uses this very quotient, with no
caller-supplied primary rank, deletion independence, or deletion equation. -/
theorem selected_short_physical_third0453
    (sl : B ⊕ (Q ⊕ T) → k) (routine : Q → J → k)
    (basicSecondary : C → J → k) (w : W → B → k) (e : WP ↪ W)
    (hsl : Function.Injective sl)
    (hw : LinearIndependent k w) (hm : ∀ u, ∑ l, w u l = 0)
    (hK : 1 + Fintype.card W ≤ finrank k (I → k))
    (hShort : Fintype.card B + Fintype.card T + Fintype.card U ≤ Fintype.card J) :
    ∃ (Del : Submodule k (J → k)) (z' : C ⊕ U → J → k)
      (D : LiteralDonor0134 k B (Q ⊕ T) I J),
      Del = Submodule.span k (Set.range (z' ∘ Sum.inr)) ∧
      LinearIndependent k (z' ∘ Sum.inr) ∧
      (∀ j : U, Del.mkQ (z' (.inr j)) = 0) ∧
      (∀ c : C, z' (.inl c) = basicSecondary c) ∧
      D.slope = sl ∧ D.speed = sl ∧
      (∀ q : Q, D.z (.inr (.inl q)) = routine q) ∧
      LinearIndependent k (TensorProduct.map
        (LinearMap.id : (I → k) →ₗ[k] (I → k)) Del.mkQ ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 D w (w ∘ e)) := by
  classical
  have hU : Fintype.card U ≤ Fintype.card J := by omega
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le hU
  let zb : U → J → k := (Pi.basisFun k J) ∘ pick
  have hZ : LinearIndependent k zb := (Pi.basisFun k J).linearIndependent.comp pick pick.injective
  let Del : Submodule k (J → k) := Submodule.span k (Set.range zb)
  have hDel : finrank k Del = Fintype.card U := finrank_span_eq_card hZ
  have hSpan := Del.finrank_quotient_add_finrank
  rw [hDel,Module.finrank_fintype_fun_eq_card] at hSpan
  have hBudget : Fintype.card B + Fintype.card T ≤ finrank k ((J → k) ⧸ Del) := by omega
  obtain ⟨z,hR,hZq⟩ := choose_short_physical_third_0245 Del.mkQ Del.mkQ_surjective routine hBudget
  obtain ⟨D,hs,hv,hDz,hLead⟩ :=
    literal_short_retained_projected_rank_0245 sl z Del.mkQ w e hsl hw hm hZq hK
  refine ⟨Del,Sum.elim basicSecondary zb,D,rfl,hZ,?_,fun _ => rfl,hs,hv,?_,hLead⟩
  · intro j
    change zb j ∈ LinearMap.ker Del.mkQ
    rw [Del.ker_mkQ]
    exact Submodule.subset_span ⟨j,rfl⟩
  · intro q
    rw [hDz]
    exact hR q

end RectangularH3.X2
#print axioms RectangularH3.X2.selected_short_physical_third0453
