import PencilHeteroGlue

namespace RectangularH3.ShortPencil.Hetero
open MvPolynomial
noncomputable section

abbrev Side (n m : ℕ) := Fin n ⊕ Fin m

def MixLane {n m : ℕ} (U V : Type) : Side n m → Type
  | .inl _ => U
  | .inr _ => V

instance {n m : ℕ} {U V : Type} (j : Side n m) [Fintype U] [Fintype V] :
    Fintype (MixLane U V j) := by cases j <;> unfold MixLane <;> infer_instance

instance {n m : ℕ} {U V : Type} (j : Side n m) [DecidableEq U] [DecidableEq V] :
    DecidableEq (MixLane U V j) := by cases j <;> unfold MixLane <;> infer_instance

def flattenMix {n m : ℕ} {U V : Type} :
    (Σ j : Side n m, MixLane U V j) ≃ ((Fin n × U) ⊕ (Fin m × V)) where
  toFun
    | ⟨.inl j,k⟩ => .inl (j,k)
    | ⟨.inr j,k⟩ => .inr (j,k)
  invFun
    | .inl (j,k) => ⟨.inl j,k⟩
    | .inr (j,k) => ⟨.inr j,k⟩
  left_inv := by rintro ⟨j|j,k⟩ <;> rfl
  right_inv := by rintro (⟨j,k⟩|⟨j,k⟩) <;> rfl

def mixMarks {n m : ℕ} {P Q U V : Type}
    (left : P → U → ℂ) (right : Q → V → ℂ) :
    ∀ j : Side n m, MixLane P Q j → MixLane U V j → ℂ
  | .inl _ => left
  | .inr _ => right

/-- The local open conditions on both types of slices use the same
parameter vector and mutually exclusive sets of actual owner labels. -/
theorem join_mix {a b n m r : ℕ} {P Q U V : Type}
    [Fintype P] [Fintype Q] [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (hmark : n*Fintype.card P+m*Fintype.card Q≤r)
    (left : P → U → ℂ) (right : Q → V → ℂ)
    (leftFull : ∀ q : P ↪ Fin r, ∃ p : Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((matrix q left).map (eval p)).mulVec)
    (rightFull : ∀ q : Q ↪ Fin r, ∃ p : Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((matrix q right).map (eval p)).mulVec) :
    GridSpan a b (n*Fintype.card U+m*Fintype.card V) r := by
  classical
  let C : (Σ j : Side n m, MixLane U V j) ≃ Fin (n*Fintype.card U+m*Fintype.card V) :=
    flattenMix.trans (Fintype.equivFinOfCardEq (by simp))
  obtain ⟨q⟩ : Nonempty ((Σ j : Side n m, MixLane P Q j) ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_congr flattenMix]
    simpa using hmark
  apply grid (Equiv.refl _) (Equiv.refl _) C q (mixMarks left right)
  rintro (j|j)
  · exact leftFull (owner q (.inl j))
  · exact rightFull (owner q (.inr j))

#print axioms join_mix
end
end RectangularH3.ShortPencil.Hetero
