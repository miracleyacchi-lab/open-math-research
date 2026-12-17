import Mathlib.Logic.Equiv.Fin.Basic
import EarlyReceiverModulo55
import Mathlib.Logic.Equiv.Sum

namespace RectangularH3.EarlyTransport46

def joinPositions {J : Type*} (X Q : J → ℕ) :
    (Σ g, Fin (X g+Q g)) ≃ ((Σ g, Fin (X g)) ⊕ (Σ g, Fin (Q g)))  :=
  (Equiv.sigmaCongrRight (fun _ => finSumFinEquiv.symm)).trans
    (Equiv.sigmaSumDistrib _ _)

def prefixSuffixJoin {I J : Type*} {U M : I → ℕ} {X Q : J → ℕ}
    (early : (Σ g, Fin (X g)) ↪ (Σ i, Fin (M i)))
    (res : (Σ g, Fin (Q g)) ↪ (Σ i, Fin (M i)))
    (hEarly : ∀ t, (early t).2.val < U (early t).1)
    (hRes : ∀ t, U (res t).1 ≤ (res t).2.val) :
    (Σ g, Fin (X g+Q g)) ↪ (Σ i, Fin (M i)) :=
  (joinPositions X Q).toEmbedding.trans
    ⟨Sum.elim early res, by
      rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (early.injective h)
      · have hy := hRes y
        change early x = res y at h
        rw [← h] at hy
        exact (Nat.not_lt_of_ge hy (hEarly x)).elim
      · have hx := hRes x
        change res x = early y at h
        rw [h] at hx
        exact (Nat.not_lt_of_ge hx (hEarly y)).elim
      · exact congrArg Sum.inr (res.injective h)⟩

/-- The slot label list is an embedding of a modulo fibre into original labels.
Its domain cardinal gives the bound on the number of actual labels listed. -/
def physicalSlotLabels {A J : Type*} {Q e : J → ℕ}
    (labels : (Σ g, Fin (Q g)) ↪ A) (g : J) (he : 0<e g) (z : Fin (e g)) :
    {i : Fin (Q g) // receiverSlot he i=z} ↪ A :=
  (Function.Embedding.subtype _).trans ((Function.Embedding.sigmaMk g).trans labels)

theorem physicalSlotCapacity {A J : Type*} {Q e : J → ℕ}
    (labels : (Σ g, Fin (Q g)) ↪ A) (g : J) (he : 0<e g) (z : Fin (e g)) :
    ∃ _ : {i : Fin (Q g) // receiverSlot he i=z} ↪ A,
      Fintype.card {i : Fin (Q g) // receiverSlot he i=z} ≤ (Q g+e g-1)/e g :=
  ⟨physicalSlotLabels labels g he z, receiverSlot_card he z⟩

#print axioms prefixSuffixJoin
#print axioms physicalSlotCapacity
end RectangularH3.EarlyTransport46
