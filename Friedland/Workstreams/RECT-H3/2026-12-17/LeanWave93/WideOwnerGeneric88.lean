import WideOldPoly84

/-! A genuine owner first-axis open on the prior chart, witnessed by
assigning basis atoms only to the named owner marks. -/
namespace RectangularH3.FortyEight.Wide67
open Matrix MvPolynomial
noncomputable section
variable {a b r s : ℕ} {η : Type} {O : Finset (Fin r)}

def ownerFirst88 (o : Fin s ↪ {i : Fin r // i ∈ O}) :
    Matrix (Fin a) (Fin s) (PriorPoly a b O η) :=
  Matrix.of fun k i => firstP (o i) k

theorem ownerFirst_open88 (o : Fin s ↪ {i : Fin r // i ∈ O}) (ha : s ≤ a) :
    Contact.Generic (fun z : PriorCoordinates a b O η → ℂ =>
      LinearIndependent ℂ ((ownerFirst88 o).map (eval z)).col) := by
  let e := Fin.castLEEmb ha
  let g : Fin s × Fin a ↪ PriorCoordinates a b O η :=
    ⟨fun p => .inl (o p.1,.inl p.2), by
      intro p q h
      have hv := Sum.inl.inj h
      exact Prod.ext (o.injective (congrArg Prod.fst hv))
        (Sum.inl.inj (congrArg Prod.snd hv))⟩
  let v : Fin s × Fin a → ℂ := fun p => ((Pi.single (e p.1) 1 : Fin a → ℂ) p.2)
  let z := Function.extend g v 0
  have he : ((ownerFirst88 o).map (eval z)).col =
      (Pi.basisFun ℂ (Fin a)) ∘ e := by
    funext i k
    change eval z (firstP (o i) k) = ((Pi.basisFun ℂ (Fin a)) (e i)) k
    rw [firstP,eval_X,Pi.basisFun_apply]
    exact g.injective.extend_apply v 0 (i,k)
  apply independent_open28 (ownerFirst88 o) z
  rw [he]
  exact (Pi.basisFun ℂ (Fin a)).linearIndependent.comp e e.injective

#print axioms ownerFirst_open88
end
end RectangularH3.FortyEight.Wide67
