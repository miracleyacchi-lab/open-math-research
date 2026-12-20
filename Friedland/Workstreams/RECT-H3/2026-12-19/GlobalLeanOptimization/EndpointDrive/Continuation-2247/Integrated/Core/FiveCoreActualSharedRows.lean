import FiveCoreSharedPhysicalRows

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {a : ℕ} {n r h : G → ℕ}

/-- All three known local conditions are stated on original complex factor
arrays, not preconstructed polynomial maps. The output uses one array
for the entire arbitrary-width physical core. -/
theorem shared_actual_factor_rows
    (e : ∀ s, Fin (r s) ⊕ Fin (h s) ≃ Fin a × Fin (n s))
    (selected : Fin a → Prop)
    (hp : ∀ s t,
      ∃ (x : ∀ g, Fin (r g) → Fin a → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
        Function.Injective (physicalPairMatrix x y
          (fun g => physicalBlockChart (x g) (y g) (e g)) selected s t).mulVec)
    (hb : ∀ s,
      ∃ (x : ∀ g, Fin (r g) → Fin a → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
        (physicalPivotBlock (x s) (y s) (e s)).det ≠ 0)
    (hr : ∀ s i, selected i →
      ∃ (x : ∀ g, Fin (r g) → Fin a → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
        Function.Injective (physicalRowChart (physicalBlockChart (x s) (y s) (e s)) i).mulVec) :
    ∃ (x : ∀ g, Fin (r g) → Fin a → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
      (∀ s t, Function.Injective (physicalPairMatrix x y
        (fun g => physicalBlockChart (x g) (y g) (e g)) selected s t).mulVec) ∧
      (∀ s, (physicalPivotBlock (x s) (y s) (e s)).det ≠ 0) ∧
      (∀ s i, selected i →
        Function.Injective (physicalRowChart (physicalBlockChart (x s) (y s) (e s)) i).mulVec) := by
  let σ := (Σ g, Fin (r g) × Fin a) ⊕ (Σ g, Fin (r g) × Fin (n g))
  let X : ∀ g, Fin (r g) → Fin a → MvPolynomial σ ℂ :=
    fun g v i => MvPolynomial.X (.inl ⟨g,v,i⟩)
  let Y : ∀ g, Fin (r g) → Fin (n g) → MvPolynomial σ ℂ :=
    fun g v j => MvPolynomial.X (.inr ⟨g,v,j⟩)
  let encode (x : ∀ g, Fin (r g) → Fin a → ℂ)
      (y : ∀ g, Fin (r g) → Fin (n g) → ℂ) : σ → ℂ
    | .inl ⟨g,v,i⟩ => x g v i
    | .inr ⟨g,v,j⟩ => y g v j
  obtain ⟨z,hpair,hpivot,hrows⟩ := shared_physical_pair_pivot_rows X Y e selected
    (fun s t => by
      obtain ⟨x,y,h⟩ := hp s t
      exact ⟨encode x y, by simpa only [X,Y,encode,eval_X] using h⟩)
    (fun s => by
      obtain ⟨x,y,h⟩ := hb s
      exact ⟨encode x y, by simpa only [X,Y,encode,eval_X] using h⟩)
    (fun s i hi => by
      obtain ⟨x,y,h⟩ := hr s i hi
      exact ⟨encode x y, by simpa only [X,Y,encode,eval_X] using h⟩)
  exact ⟨(fun g ν i => eval z (X g ν i)), (fun g ν j => eval z (Y g ν j)),
    hpair,hpivot,hrows⟩

#print axioms shared_actual_factor_rows
end RectangularH3.FiveCorePoles.Cotangent
