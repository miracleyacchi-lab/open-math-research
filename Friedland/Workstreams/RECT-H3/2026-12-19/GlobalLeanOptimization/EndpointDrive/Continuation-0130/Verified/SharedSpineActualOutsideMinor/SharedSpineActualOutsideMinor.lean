import SharedSpineActualSupportSingular
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- A nonzero retained minor of the literal pair-velocity evaluations
supplies precisely the quotient generation required by formula (4).
No equivalence of quotient spaces is constructed. -/
theorem actual_outside_onto_of_selected_restriction_minor
    {a b c w : ℕ}
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b))
    (x : Fin a → ℂ) (y : Fin b → ℂ) (U : Submodule ℂ (Vel a b))
    (z : Fin w → Fin c → ℂ) (rows : Fin w → U)
    (hminor : Matrix.det (fun i j : Fin w =>
      T (z j) (pairD x (rows i).val.1 y (rows i).val.2) :
      Matrix (Fin w) (Fin w) ℂ) ≠ 0)
    (hrank : finrank ℂ (LinearMap.range
      ((((pairDLinear x y).comp U.subtype).dualMap).comp
        (LinearMap.range T).subtype)) ≤ w) :
    let P := LinearMap.range T
    let f : Fin w → P := fun j => ⟨T (z j), ⟨z j,rfl⟩⟩
    let C₀ := Submodule.span ℂ (Set.range f)
    ∀ u : P ⧸ C₀, ∃ p : P,
      p.val ∈ actual_raw_singular_support T x y U ∧ C₀.mkQ p = u := by
  classical
  dsimp only
  let P := LinearMap.range T
  let f : Fin w → P := fun j => ⟨T (z j), ⟨z j,rfl⟩⟩
  let C₀ := Submodule.span ℂ (Set.range f)
  let D := ((pairDLinear x y).comp U.subtype).dualMap.comp P.subtype
  let A : Matrix (Fin w) (Fin w) ℂ :=
    fun i j => T (z j) (pairD x (rows i).val.1 y (rows i).val.2)
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hminor)
  have hLI : LinearIndependent ℂ (D ∘ f) := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    have he (i : Fin w) := DFunLike.congr_fun hb (rows i)
    have hz : A.mulVec b = 0 := by
      funext i
      have h := he i
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
      change (∑ j, b j * A i j) = 0 at h
      simpa only [Matrix.mulVec, dotProduct, mul_comm, Pi.zero_apply] using h
    have hc : b = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hA
      (hz.trans (Matrix.mulVec_zero A).symm)
    intro i
    exact congrFun hc i
  have hle : Submodule.span ℂ (Set.range (D ∘ f)) ≤ LinearMap.range D :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact ⟨f j,rfl⟩)
  have hspan : Submodule.span ℂ (Set.range (D ∘ f)) = LinearMap.range D :=
    Submodule.eq_of_le_of_finrank_le hle
      (by rw [finrank_span_eq_card hLI,Fintype.card_fin]; exact hrank)
  have hm : C₀.map D = LinearMap.range D := by
    change (Submodule.span ℂ (Set.range f)).map D = _
    rw [Submodule.map_span, ← Set.range_comp, hspan]
  intro u
  obtain ⟨v,hv⟩ := C₀.mkQ_surjective u
  have hx : D v ∈ C₀.map D := hm.symm ▸ LinearMap.mem_range_self D v
  obtain ⟨s,hs,he⟩ := Submodule.mem_map.mp hx
  refine ⟨v-s, ⟨(v-s).property, ?_⟩,?_⟩
  · change D (v-s) = 0
    rw [map_sub,he,sub_self]
  · change C₀.mkQ (v-s) = u
    have hz : C₀.mkQ s = 0 := (Submodule.Quotient.mk_eq_zero C₀).mpr hs
    rw [map_sub,hv,hz,sub_zero]

#print axioms actual_outside_onto_of_selected_restriction_minor
end RectangularH3.SharedSpine.Literal
