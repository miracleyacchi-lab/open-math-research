import WideOldColumns83

/-! The old-span matrix itself, on one owner's prior variables. -/
namespace RectangularH3.FortyEight.Wide67
open MvPolynomial
noncomputable section
open Classical
variable {a b c r s : ℕ} {η ι : Type} {O : Finset (Fin r)}

abbrev OldIndex84 (a b s : ℕ) (ι : Type) :=
  (Fin s × (Fin a ⊕ Fin b)) ⊕ (ι ⊕ Unit)

def leftOld84 (o : Fin s ↪ {i : Fin r // i ∈ O})
    (Q : ι → Fin b → Fin a → PriorPoly a b O η)
    (β : {i : Fin r // i ∈ O}) (u : Fin a → η) (v : Fin b → η) (τ : η) :
    PairPolys a b (OldIndex84 a b s ι) (PriorCoordinates a b O η) :=
  Sum.elim
    (fun p j k => p.2.elim
      (fun l => secondP (o p.1) j * C ((Pi.single l 1 : Fin a → ℂ) k))
      (fun l => C ((Pi.single l 1 : Fin b → ℂ) j) * firstP (o p.1) k))
    (Sum.elim Q (fun _ => bridgeLeftP β u v τ))

def ownerLabels84 (o : Fin s ↪ {i : Fin r // i ∈ O}) : Fin s ↪ Fin r :=
  ⟨fun i => (o i).val, fun _ _ h => o.injective (Subtype.ext h)⟩

theorem eval_leftOld84 (o : Fin s ↪ {i : Fin r // i ∈ O})
    (Q : ι → Fin b → Fin a → PriorPoly a b O η)
    (β : {i : Fin r // i ∈ O}) (u : Fin a → η) (v : Fin b → η) (τ : η)
    (z : RawMarks a b r η → ℂ) (Z : TripleMarks28 r a b c → ℂ)
    (hZ : ∀ k : Marks25 r a b, Z (.inl k) = z (.inl k)) :
    oldColumns (leftOld84 o Q β u v τ) (z ∘ priorEmbedding O) =
      fixedColumns83 Z (ownerLabels84 o)
        (fun i j k => eval (z ∘ priorEmbedding O) (Q i j k))
        (fun j k => (z (.inl (β.val,.inr j)) + z (.inr τ) * z (.inr (v j))) *
          z (.inr (u k))) := by
  funext i j k
  rcases i with ⟨i,l|l⟩|(i|i)
  · change eval (z ∘ priorEmbedding O) (secondP (o i) j * C ((Pi.single l 1 : Fin a → ℂ) k)) =
      Z (.inl ((o i).val,.inr j)) * (Pi.single l 1 : Fin a → ℂ) k
    rw [map_mul,eval_C,hZ,secondP,eval_X]
    rfl
  · change eval (z ∘ priorEmbedding O) (C ((Pi.single l 1 : Fin b → ℂ) j) * firstP (o i) k) =
      (Pi.single l 1 : Fin b → ℂ) j * Z (.inl ((o i).val,.inl k))
    rw [map_mul,eval_C,hZ,firstP,eval_X]
    rfl
  · rfl
  · exact eval_bridgeLeftP z β u v τ j k

variable [Fintype ι]

theorem rank_leftOld84 (o : Fin s ↪ {i : Fin r // i ∈ O})
    (Q : ι → Fin b → Fin a → PriorPoly a b O η)
    (β : {i : Fin r // i ∈ O}) (u : Fin a → η) (v : Fin b → η) (τ : η)
    (z : RawMarks a b r η → ℂ) (Z : TripleMarks28 r a b c → ℂ)
    (hZ : ∀ k : Marks25 r a b, Z (.inl k) = z (.inl k))
    (hX : LinearIndependent ℂ (xMark28 Z ∘ ownerLabels84 o)) :
    Module.finrank ℂ (oldSpace (leftOld84 o Q β u v τ) (z ∘ priorEmbedding O)) + s*s ≤
      s*(a+b) + Fintype.card ι + 1 := by
  unfold oldSpace
  rw [eval_leftOld84 o Q β u v τ z Z hZ]
  exact fixedColumns_bound83 Z (ownerLabels84 o) hX _ _

#print axioms eval_leftOld84
#print axioms rank_leftOld84
end
end RectangularH3.FortyEight.Wide67
