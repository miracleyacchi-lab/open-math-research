import WideLabels80

/-! Polynomial representatives of the shared bridge. No inversion of
the parameter or use of a claimed rank is needed to construct them. -/
namespace RectangularH3.FortyEight.Wide67
open MvPolynomial
noncomputable section
variable {a b r : ℕ} {η : Type} {O : Finset (Fin r)}

abbrev PriorPoly (a b : ℕ) (O : Finset (Fin r)) (η : Type) :=
  MvPolynomial (PriorCoordinates a b O η) ℂ

def firstP (i : {i : Fin r // i ∈ O}) (k : Fin a) : PriorPoly a b O η :=
  X (.inl (i,.inl k))

def secondP (i : {i : Fin r // i ∈ O}) (j : Fin b) : PriorPoly a b O η :=
  X (.inl (i,.inr j))

def auxiliaryP (i : η) : PriorPoly a b O η := X (.inr i)

def bridgeLeftP (β : {i : Fin r // i ∈ O}) (u : Fin a → η) (v : Fin b → η)
    (s : η) (j : Fin b) (k : Fin a) : PriorPoly a b O η :=
  (secondP β j + auxiliaryP s * auxiliaryP (v j)) * auxiliaryP (u k)

def bridgeRightP (α : {i : Fin r // i ∈ O}) (u : Fin a → η) (v : Fin b → η)
    (s : η) (j : Fin b) (k : Fin a) : PriorPoly a b O η :=
  auxiliaryP (v j) * (firstP α k + auxiliaryP s * auxiliaryP (u k))

/-- Both entries evaluate against the actual master mark list, with
no dependence on any additional fixed radial indexed by C \ O. -/
theorem eval_bridgeLeftP (z : RawMarks a b r η → ℂ)
    (β : {i : Fin r // i ∈ O}) (u : Fin a → η) (v : Fin b → η)
    (s : η) (j : Fin b) (k : Fin a) :
    eval (z ∘ priorEmbedding O) (bridgeLeftP β u v s j k) =
      (z (.inl (β.val,.inr j)) + z (.inr s) * z (.inr (v j))) * z (.inr (u k)) := by
  simp only [bridgeLeftP,secondP,auxiliaryP,map_mul,map_add,eval_X]
  rfl

theorem eval_bridgeRightP (z : RawMarks a b r η → ℂ)
    (α : {i : Fin r // i ∈ O}) (u : Fin a → η) (v : Fin b → η)
    (s : η) (j : Fin b) (k : Fin a) :
    eval (z ∘ priorEmbedding O) (bridgeRightP α u v s j k) =
      z (.inr (v j)) * (z (.inl (α.val,.inl k)) + z (.inr s) * z (.inr (u k))) := by
  simp only [bridgeRightP,firstP,auxiliaryP,map_mul,map_add,eval_X]
  rfl

#print axioms eval_bridgeLeftP
#print axioms eval_bridgeRightP
end
end RectangularH3.FortyEight.Wide67
