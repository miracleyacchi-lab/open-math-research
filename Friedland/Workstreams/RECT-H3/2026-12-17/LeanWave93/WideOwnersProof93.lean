import WideOwnerGeneric88

/-! A physical owner list has independent first and second axis marks
on a single open over exactly the prior chart variables. -/
namespace RectangularH3.FortyEight.Wide67
open Matrix MvPolynomial
noncomputable section
variable {a b r s : ℕ} {η : Type} {O : Finset (Fin r)}

def ownerSecond93 (o : Fin s ↪ {i : Fin r // i ∈ O}) :
    Matrix (Fin b) (Fin s) (PriorPoly a b O η) :=
  Matrix.of fun k i => secondP (o i) k

theorem ownerSecond_open93 (o : Fin s ↪ {i : Fin r // i ∈ O}) (hb : s ≤ b) :
    Contact.Generic (fun z : PriorCoordinates a b O η → ℂ =>
      LinearIndependent ℂ ((ownerSecond93 o).map (eval z)).col) := by
  let e := Fin.castLEEmb hb
  let g : Fin s × Fin b ↪ PriorCoordinates a b O η :=
    ⟨fun p => .inl (o p.1,.inr p.2), by
      intro p q h
      have hv := Sum.inl.inj h
      exact Prod.ext (o.injective (congrArg Prod.fst hv))
        (Sum.inr.inj (congrArg Prod.snd hv))⟩
  let v : Fin s × Fin b → ℂ := fun p => ((Pi.single (e p.1) 1 : Fin b → ℂ) p.2)
  let z := Function.extend g v 0
  have he : ((ownerSecond93 o).map (eval z)).col =
      (Pi.basisFun ℂ (Fin b)) ∘ e := by
    funext i k
    change eval z (secondP (o i) k) = ((Pi.basisFun ℂ (Fin b)) (e i)) k
    rw [secondP,eval_X,Pi.basisFun_apply]
    exact g.injective.extend_apply v 0 (i,k)
  apply independent_open28 (ownerSecond93 o) z
  rw [he]
  exact (Pi.basisFun ℂ (Fin b)).linearIndependent.comp e e.injective

theorem two_axes_owners_open93 (o : Fin s ↪ {i : Fin r // i ∈ O})
    (ha : s ≤ a) (hb : s ≤ b) :
    Contact.Generic (fun z : PriorCoordinates a b O η → ℂ =>
      LinearIndependent ℂ ((ownerFirst88 o).map (eval z)).col ∧
      LinearIndependent ℂ ((ownerSecond93 o).map (eval z)).col) :=
  (ownerFirst_open88 o ha).and (ownerSecond_open93 o hb)

#print axioms two_axes_owners_open93
end
end RectangularH3.FortyEight.Wide67
