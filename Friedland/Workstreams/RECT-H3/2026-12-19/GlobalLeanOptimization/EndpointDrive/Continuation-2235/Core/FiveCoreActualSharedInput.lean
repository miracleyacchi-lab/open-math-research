import FiveCoreSharedPhysicalWitness

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {a : ℕ} {n r h : G → ℕ}

/-- All original factor coordinates are independent before the same-point
witness is chosen. No polynomiality premise on the finite certificates. -/
theorem shared_actual_factor_input
    (e : ∀ s, Fin (r s) ⊕ Fin (h s) ≃ Fin a × Fin (n s))
    (selected : Fin a → Prop)
    (localPair : ∀ s t,
      ∃ (x : ∀ g, Fin (r g) → Fin a → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
        Function.Injective (physicalPairMatrix x y
          (fun g => physicalBlockChart (x g) (y g) (e g)) selected s t).mulVec)
    (localPivot : ∀ s,
      ∃ (x : ∀ g, Fin (r g) → Fin a → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
        (physicalPivotBlock (x s) (y s) (e s)).det ≠ 0) :
    ∃ (x : ∀ g, Fin (r g) → Fin a → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
      (∀ s t, Function.Injective (physicalPairMatrix x y
        (fun g => physicalBlockChart (x g) (y g) (e g)) selected s t).mulVec) ∧
      (∀ s, (physicalPivotBlock (x s) (y s) (e s)).det ≠ 0) := by
  let σ := (Σ g, Fin (r g) × Fin a) ⊕ (Σ g, Fin (r g) × Fin (n g))
  let X : ∀ g, Fin (r g) → Fin a → MvPolynomial σ ℂ :=
    fun g v i => MvPolynomial.X (.inl ⟨g,v,i⟩)
  let Y : ∀ g, Fin (r g) → Fin (n g) → MvPolynomial σ ℂ :=
    fun g v j => MvPolynomial.X (.inr ⟨g,v,j⟩)
  let encode (x : ∀ g, Fin (r g) → Fin a → ℂ)
      (y : ∀ g, Fin (r g) → Fin (n g) → ℂ) : σ → ℂ
    | .inl ⟨g,v,i⟩ => x g v i
    | .inr ⟨g,v,j⟩ => y g v j
  obtain ⟨z,hpair,hpivot⟩ := shared_physical_pair_and_pivot_witness X Y e selected
    (fun s t => by
      obtain ⟨x,y,h⟩ := localPair s t
      exact ⟨encode x y, by simpa only [X,Y,encode,eval_X] using h⟩)
    (fun s => by
      obtain ⟨x,y,h⟩ := localPivot s
      exact ⟨encode x y, by simpa only [X,Y,encode,eval_X] using h⟩)
  exact ⟨(fun g ν i => eval z (X g ν i)), (fun g ν j => eval z (Y g ν j)), hpair, hpivot⟩

#print axioms shared_actual_factor_input
end RectangularH3.FiveCorePoles.Cotangent
