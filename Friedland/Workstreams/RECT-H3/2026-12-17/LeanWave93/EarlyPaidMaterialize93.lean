import EarlyPhysicalTransport92
import Mathlib.Data.Fintype.EquivFin

namespace RectangularH3.EarlyTransport46

/-- Choose the actual prefix address of a finite paid unit, in its own endpoint fibre. -/
noncomputable def paidAddress93 {U A : Type*} [Fintype U] [DecidableEq A]
    (endpoint : U → A) (m : A → Nat)
    (hc : ∀ a, Fintype.card {u : U // endpoint u = a} = m a) :
    U ≃ (Σ a, Fin (m a)) :=
  (Equiv.sigmaFiberEquiv endpoint).symm.trans
    (Equiv.sigmaCongrRight fun a => Fintype.equivFinOfCardEq (hc a))

@[simp] theorem paidAddress_endpoint93 {U A : Type*} [Fintype U] [DecidableEq A]
    (endpoint : U → A) (m : A → Nat)
    (hc : ∀ a, Fintype.card {u : U // endpoint u = a} = m a) (u : U) :
    (paidAddress93 endpoint m hc u).1 = endpoint u := rfl

/-- Materialize each paid edge unit in a distinct actual sender prefix and
receiver prefix. This preserves the physical endpoint of every charge. -/
theorem materialize_paid_units93 {U I G : Type*} [Fintype U] [DecidableEq I] [DecidableEq G]
    (src : U → I) (dst : U → G) (S : I → Nat) (Q : G → Nat) (U₀ : I → Nat) (V₀ : G → Nat)
    (hS : ∀ i, U₀ i ≤ S i) (hQ : ∀ g, V₀ g ≤ Q g)
    (hs : ∀ i, Fintype.card {u : U // src u = i} = U₀ i)
    (ht : ∀ g, Fintype.card {u : U // dst u = g} = V₀ g) :
    ∃ (s : U ↪ (Σ i, Fin (S i))) (t : U ↪ (Σ g, Fin (Q g))),
      (∀ u, (s u).1 = src u ∧ (s u).2.val < U₀ (src u)) ∧
      (∀ u, (t u).1 = dst u ∧ (t u).2.val < V₀ (dst u)) ∧
      (∀ x : Σ i, Fin (S i), x.2.val < U₀ x.1 → x ∈ Set.range s) ∧
      (∀ x : Σ g, Fin (Q g), x.2.val < V₀ x.1 → x ∈ Set.range t) := by
  let es := paidAddress93 src U₀ hs
  let et := paidAddress93 dst V₀ ht
  let ps : (Σ i, Fin (U₀ i)) ↪ (Σ i, Fin (S i)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl I) (fun i => Fin.castLEEmb (hS i))
  let pt : (Σ g, Fin (V₀ g)) ↪ (Σ g, Fin (Q g)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl G) (fun g => Fin.castLEEmb (hQ g))
  refine ⟨es.toEmbedding.trans ps,et.toEmbedding.trans pt,?_,?_,?_,?_⟩
  · intro u
    exact ⟨rfl,(es u).2.isLt⟩
  · intro u
    exact ⟨rfl,(et u).2.isLt⟩
  · rintro ⟨i,k⟩ hk
    let y : Σ i, Fin (U₀ i) := ⟨i,⟨k.val,hk⟩⟩
    refine ⟨es.symm y,?_⟩
    change ps (es (es.symm y)) = _
    rw [es.apply_symm_apply]
    rfl
  · rintro ⟨i,k⟩ hk
    let y : Σ i, Fin (V₀ i) := ⟨i,⟨k.val,hk⟩⟩
    refine ⟨et.symm y,?_⟩
    change pt (et (et.symm y)) = _
    rw [et.apply_symm_apply]
    rfl

#print axioms materialize_paid_units93
end RectangularH3.EarlyTransport46
