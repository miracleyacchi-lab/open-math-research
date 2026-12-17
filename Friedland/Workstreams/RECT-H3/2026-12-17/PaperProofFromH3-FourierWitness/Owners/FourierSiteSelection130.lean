import FourierSelect130
import Mathlib.Logic.Embedding.Basic

/-! Collect the genuine, sitewise named kernel slots as one global
embedding of the capacity owner list, without changing its site mark. -/
namespace RectangularH3.Fourier130

def collectSlots {O : Type*} {b n : ℕ} (site : O → Fin b)
    (slot : ∀ j, {ω : O // site ω = j} ↪ Fin n) : O ↪ Fin b × Fin n :=
  (Equiv.sigmaFiberEquiv site).symm.toEmbedding.trans
    (((Function.Embedding.refl (Fin b)).sigmaMap slot).trans
      (Equiv.sigmaEquivProd (Fin b) (Fin n)).toEmbedding)

theorem collectSlots_apply {O : Type*} {b n : ℕ} (site : O → Fin b)
    (slot : ∀ j, {ω : O // site ω = j} ↪ Fin n) (i : O) :
    collectSlots site slot i = (site i,slot (site i) ⟨i,rfl⟩) := rfl

theorem collected_first_mark {O V : Type*} {b n : ℕ} (site : O → Fin b)
    (slot : ∀ j, {ω : O // site ω = j} ↪ Fin n) (v : Fin b → Fin n → V)
    (x : O → V) (h : ∀ j i, v j (slot j i) = x i.val) (i : O) :
    v (collectSlots site slot i).1 (collectSlots site slot i).2 = x i := h _ _

#print axioms collectSlots_apply
#print axioms collected_first_mark
end RectangularH3.Fourier130
