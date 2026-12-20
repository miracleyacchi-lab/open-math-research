import SharedSpineActualOutsideMinor
import Mathlib.LinearAlgebra.Vandermonde

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- The actual deleted-label third roster still generates every restriction.
Consequently the full restriction rank is witnessed by w original labels
different from the outside mark. This is the special configuration used
before permuting labels and taking the nonzero product. -/
theorem actual_outside_selected_of_vandermonde
    {a b c r w : ℕ} (hcr : c≤r)
    (i : Fin (r+1)) (u : Fin (r+1) → ℂ) (hu : Function.Injective u)
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b))
    (x : Fin a → ℂ) (y : Fin b → ℂ) (U : Submodule ℂ (Vel a b))
    (hrank : finrank ℂ (LinearMap.range
      (((pairDLinear x y).comp U.subtype).dualMap.comp T)) = w) :
    ∃ j : Fin w ↪ Fin (r+1),
      (∀ t, j t ≠ i) ∧
      LinearIndependent ℂ (fun t => (((pairDLinear x y).comp U.subtype).dualMap.comp T)
        (fun k : Fin c => u (j t) ^ k.val)) := by
  classical
  let z : Fin c → Fin (r+1) := fun t => i.succAbove (Fin.castLE hcr t)
  have hz : Function.Injective z := Fin.succAbove_right_injective.comp (Fin.castLE_injective hcr)
  let B := Matrix.vandermonde (u ∘ z)
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr (hu.comp hz)))
  have hsp : Submodule.span ℂ (Set.range B.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row B, Matrix.rank_of_isUnit B hB, Module.finrank_pi]
  let D := ((pairDLinear x y).comp U.subtype).dualMap.comp T
  let v := D ∘ B.row
  have hv : Submodule.span ℂ (Set.range v) = LinearMap.range D := by
    change Submodule.span ℂ (Set.range (D ∘ B.row)) = _
    rw [Set.range_comp, ← Submodule.map_span, hsp, Submodule.map_top]
  obtain ⟨κ,j,hj,hjspan,hjLI⟩ := exists_linearIndependent' ℂ v
  let : Finite κ := Finite.of_injective j hj
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = w := by
    rw [← finrank_span_eq_card hjLI, hjspan,hv]
    exact hrank
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let out : Fin w ↪ Fin (r+1) := ⟨z ∘ j ∘ e, hz.comp (hj.comp e.injective)⟩
  refine ⟨out, fun t => Fin.succAbove_ne i (Fin.castLE hcr (j (e t))),?_⟩
  exact (hjLI.comp e e.injective)

#print axioms actual_outside_selected_of_vandermonde
end RectangularH3.SharedSpine.Literal
