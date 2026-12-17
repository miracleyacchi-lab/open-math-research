import WideOldPoly84

/-! A designated ordinary slot uses its original first-source and
second-source labels. Both labels belong to the owner's prior chart. -/
namespace RectangularH3.FortyEight.Wide67
open MvPolynomial
noncomputable section
variable {a b r : ℕ} {η ι : Type} {O : Finset (Fin r)}

def ordinaryLabels88 (fst snd : ι → {i : Fin r // i ∈ O}) :
    ι → Fin b → Fin a → PriorPoly a b O η :=
  fun i j k => secondP (snd i) j * firstP (fst i) k

theorem eval_ordinaryLabels88 (fst snd : ι → {i : Fin r // i ∈ O})
    (z : RawMarks a b r η → ℂ) (i : ι) (j : Fin b) (k : Fin a) :
    eval (z ∘ priorEmbedding O) (ordinaryLabels88 fst snd i j k) =
      z (.inl ((snd i).val,.inr j)) * z (.inl ((fst i).val,.inl k)) := by
  rw [ordinaryLabels88,secondP,firstP,map_mul,eval_X,eval_X]
  rfl

#print axioms eval_ordinaryLabels88
end
end RectangularH3.FortyEight.Wide67
