import FiveCorePhysicalCommonGeneric
import FiveCoreFirstThreePhysical

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial RectangularH3.Contact
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n r h : G → ℕ}

/-- Add the three genuine reserve rows on the same original factor
space, not as independently chosen rows after the core is fixed. -/
theorem shared_actual_factor_reserve
    (e : ∀ s, Fin (r s) ⊕ Fin (h s) ≃ Fin 6 × Fin (n s))
    (selected : Fin 6 → Prop)
    (hp : ∀ s t,
      ∃ (x : ∀ g, Fin (r g) → Fin 6 → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
        Function.Injective (physicalPairMatrix x y
          (fun g => physicalBlockChart (x g) (y g) (e g)) selected s t).mulVec)
    (hb : ∀ s,
      ∃ (x : ∀ g, Fin (r g) → Fin 6 → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
        (physicalPivotBlock (x s) (y s) (e s)).det ≠ 0)
    (hr : ∀ s i, selected i →
      ∃ (x : ∀ g, Fin (r g) → Fin 6 → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
        Function.Injective (physicalRowChart (physicalBlockChart (x s) (y s) (e s)) i).mulVec)
    (h3 : ∀ s,
      ∃ (x : ∀ g, Fin (r g) → Fin 6 → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
        Function.Surjective (physicalFirstThreeRows
          (physicalBlockChart (x s) (y s) (e s))).mulVec) :
    ∃ (x : ∀ g, Fin (r g) → Fin 6 → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
      (∀ s t, Function.Injective (physicalPairMatrix x y
        (fun g => physicalBlockChart (x g) (y g) (e g)) selected s t).mulVec) ∧
      (∀ s, (physicalPivotBlock (x s) (y s) (e s)).det ≠ 0) ∧
      (∀ s i, selected i →
        Function.Injective (physicalRowChart (physicalBlockChart (x s) (y s) (e s)) i).mulVec) ∧
      (∀ s, Function.Surjective (physicalFirstThreeRows
          (physicalBlockChart (x s) (y s) (e s))).mulVec) := by
  let σ := (Σ g, Fin (r g) × Fin 6) ⊕ (Σ g, Fin (r g) × Fin (n g))
  let X : ∀ g, Fin (r g) → Fin 6 → MvPolynomial σ ℂ :=
    fun g v i => MvPolynomial.X (.inl ⟨g,v,i⟩)
  let Y : ∀ g, Fin (r g) → Fin (n g) → MvPolynomial σ ℂ :=
    fun g v j => MvPolynomial.X (.inr ⟨g,v,j⟩)
  let encode (x : ∀ g, Fin (r g) → Fin 6 → ℂ)
      (y : ∀ g, Fin (r g) → Fin (n g) → ℂ) : σ → ℂ
    | .inl ⟨g,v,i⟩ => x g v i
    | .inr ⟨g,v,j⟩ => y g v j
  have common := generic_physical_pair_pivot_rows X Y e selected
    (fun s t => by obtain ⟨x,y,h⟩ := hp s t; exact ⟨encode x y, by simpa only [X,Y,encode,eval_X] using h⟩)
    (fun s => by obtain ⟨x,y,h⟩ := hb s; exact ⟨encode x y, by simpa only [X,Y,encode,eval_X] using h⟩)
    (fun s i hi => by obtain ⟨x,y,h⟩ := hr s i hi; exact ⟨encode x y, by simpa only [X,Y,encode,eval_X] using h⟩)
  have extra (s : G) :
      Generic (fun z : σ → ℂ => Function.Surjective (physicalFirstThreeRows
        (physicalBlockChart (fun ν i => eval z (X s ν i))
          (fun ν j => eval z (Y s ν j)) (e s))).mulVec) := by
    let D := physicalFirstThreeRows (physicalBlockChart (X s) (Y s) (e s))
    have H (z : σ → ℂ) : D.map (eval z) = physicalFirstThreeRows
        (physicalBlockChart (fun ν i => eval z (X s ν i))
          (fun ν j => eval z (Y s ν j)) (e s)) := by
      change physicalFirstThreeRows ((physicalBlockChart (X s) (Y s) (e s)).map (eval z)) = _
      rw [physicalBlockChart_map]
    have Hsur : ∃ z : σ → ℂ, Function.Surjective (D.map (eval z)).mulVec := by
      obtain ⟨x,y,h⟩ := h3 s
      refine ⟨encode x y,?_⟩
      rw [H]
      simpa only [X,Y,encode,eval_X] using h
    exact (generic_surjective D Hsur).mono (fun z Hz => by rwa [H] at Hz)
  have HI : Infinite ℂ := Infinite.of_injective (fun i : ℕ => (i : ℂ)) Nat.cast_injective
  obtain ⟨z,⟨hpair,hpivot,hrows⟩,hthree⟩ := (common.and (generic_forall extra)).nonempty
  exact ⟨(fun g ν i => eval z (X g ν i)),(fun g ν j => eval z (Y g ν j)),
    hpair,hpivot,hrows,hthree⟩

#print axioms shared_actual_factor_reserve
end RectangularH3.FiveCorePoles.Cotangent
