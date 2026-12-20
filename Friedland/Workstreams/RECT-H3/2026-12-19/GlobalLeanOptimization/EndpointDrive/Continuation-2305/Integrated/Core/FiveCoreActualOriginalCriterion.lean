import FiveCoreSharedPhysicalFin
import FiveCoreActualSharedRows

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
open scoped BigOperators

/-- At one common set of original factors the original cotangent
criterion is valid, including actual radial exactness, radial
independence and all selected row injections. The remaining premises
on T are precisely that T annihilates the original differential;
they are not new rank, basis, or unrelated point hypotheses. -/
theorem shared_original_physical_cotangent_criterion
    {G : Type*} [Fintype G] [DecidableEq G]
    {a b H R : ℕ} {n r h : G → ℕ}
    (e : ∀ s, Fin (r s) ⊕ Fin (h s) ≃ Fin a × Fin (n s))
    (eB : Fin b ≃ Σ s, Fin (n s)) (eH : Fin H ≃ Σ s, Fin (h s))
    (eR : Fin R ≃ Σ s, Fin (r s))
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
      let X := fun v : Fin R => x (eR v).1 (eR v).2
      let Y := fun v : Fin R => groupVector (eR v).1 (y (eR v).1 (eR v).2) ∘ eB
      let F := fun g => physicalBlockChart (x g) (y g) (e g)
      let Q := (physicalBlockQuotient F).submatrix eH ((Equiv.refl (Fin a)).prodCongr eB)
      (∀ s i, selected i → Function.Injective (physicalRowChart (F s) i).mulVec) ∧
      Function.Surjective Q.mulVecLin ∧
      (∀ T : Fin a → Matrix (Fin b) (Fin H) ℂ,
        (∀ i, ¬selected i → T i = 0) →
        (∀ i, selected i → T i * rowMap Q i = 0) →
        (∀ S : Matrix (Fin H) (Fin H) ℂ, ∑ i, Matrix.trace (T i * rowMap (S*Q) i)=0) →
        (∀ u v (Pdot : Matrix (Fin H) (Fin a × Fin b) ℂ),
          Pdot * radialColumns X Y + Q * radialDiff X u Y v = 0 →
            ∑ i, Matrix.trace (T i * rowMap Pdot i) = 0) →
        T = 0) := by
  obtain ⟨x,y,hpair,hpiv,hrow⟩ := shared_actual_factor_rows e selected hp hb hr
  obtain ⟨ha,hq,hexact⟩ := physical_original_chart_exact x y e eB eH eR hpiv
  refine ⟨x,y,hrow,hq,?_⟩
  intro T hOff hOn hBasis hAnn
  exact same_physical_blocks_original_cotangent_zero x y
    (fun g => physicalBlockChart (x g) (y g) (e g)) selected eB eH eR hpair T
    hexact ha hOff hOn hBasis hAnn

#print axioms shared_original_physical_cotangent_criterion
end RectangularH3.FiveCorePoles.Cotangent
