import FiveCorePhysicalBlockReindex
import FiveCorePhysicalPairMatrix

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix LinearMap
open scoped BigOperators

/-- Original arbitrary-block cotangent zero at a single physical
configuration. All row/column/radial labels are retained by eB,eH,eR.
The per-pair tests are taken on x,y,F of this same configuration. -/
theorem same_physical_blocks_original_cotangent_zero
    {G : Type*} [Fintype G] [DecidableEq G]
    {a b H R : ℕ} {n r h : G → ℕ}
    (x : ∀ s, Fin (r s) → Fin a → ℂ) (y : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    (selected : Fin a → Prop)
    (eB : Fin b ≃ Σ s, Fin (n s)) (eH : Fin H ≃ Σ s, Fin (h s))
    (eR : Fin R ≃ Σ s, Fin (r s))
    (hinj : ∀ s t, Function.Injective (physicalPairMatrix x y F selected s t).mulVec)
    (T : Fin a → Matrix (Fin b) (Fin H) ℂ) :
    let X := fun v : Fin R => x (eR v).1 (eR v).2
    let Y := fun v : Fin R => groupVector (eR v).1 (y (eR v).1 (eR v).2) ∘ eB
    let P := (physicalBlockQuotient F).submatrix eH ((Equiv.refl (Fin a)).prodCongr eB)
    LinearMap.range (radialColumns X Y).mulVecLin = LinearMap.ker P.mulVecLin →
    Function.Injective (radialColumns X Y).mulVecLin →
    (∀ i, ¬selected i → T i = 0) →
    (∀ i, selected i → T i * rowMap P i = 0) →
    (∀ S : Matrix (Fin H) (Fin H) ℂ, ∑ i, Matrix.trace (T i * rowMap (S*P) i)=0) →
    (∀ u v (Pdot : Matrix (Fin H) (Fin a × Fin b) ℂ),
      Pdot * radialColumns X Y + P * radialDiff X u Y v = 0 →
        ∑ i, Matrix.trace (T i * rowMap Pdot i) = 0) →
    T = 0 := by
  dsimp only
  intro hExact hIndependent hOff hOn hBasis hAnnihilate
  exact original_differential_cotangent_zero _ _ _ T selected hExact hIndependent
    hOff hOn hBasis hAnnihilate
    (original_tests_of_shared_physical_blocks x y F selected eB eH eR
      (fun s t => physicalPairTests_of_literal_injective x y F selected s t (hinj s t)))

#print axioms same_physical_blocks_original_cotangent_zero
end RectangularH3.FiveCorePoles.Cotangent
