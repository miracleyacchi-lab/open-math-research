import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# A uniform nonzero test on a closed cone is open

For a matrix rank condition the cone is the common zero set of the
relevant minors. Normalization must use a sphere of all matrices, not
a compactness assumption about a possibly unbounded factorization.
-/
namespace RectangularH3.Contact

theorem open_kernel_avoids_cone {P V W : Type*}
    [TopologicalSpace P] [NormedAddCommGroup V] [ProperSpace V] [NormedSpace ℂ V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [T2Space W]
    (D : Set V) (hD : IsClosed D) (scale : ∀ (z : ℂ) v, v ∈ D → z • v ∈ D)
    (F : P → V →ₗ[ℂ] W) (hF : Continuous fun pv : P × V => F pv.1 pv.2) :
    IsOpen {p : P | ∀ v ∈ D, F p v = 0 → v = 0} := by
  let S := Metric.sphere (0 : V) 1 ∩ D
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right hD
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let T : Set (P × S) := {ps | F ps.1 ps.2.val = 0}
  have hc : IsClosed T := by
    apply isClosed_eq _ continuous_const
    exact hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hp : IsClosed (Prod.fst '' T) := isClosedMap_fst_of_compactSpace T hc
  have he : {p : P | ∀ v ∈ D, F p v = 0 → v = 0} = (Prod.fst '' T)ᶜ := by
    ext p
    constructor
    · intro hg hx
      obtain ⟨⟨p',v⟩,ht,hp'⟩ := hx
      change p' = p at hp'
      subst p'
      have hz : v.val = 0 := hg v.val v.property.2 ht
      have hn : ‖v.val‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using v.property.1
      simp [hz] at hn
    · intro hi v hv hf
      by_contra hn
      have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hn
      let z : ℂ := (‖v‖⁻¹ : ℝ)
      have hz : ‖z • v‖ = 1 := by
        rw [norm_smul,show ‖z‖=‖v‖⁻¹ from by
          unfold z
          rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]]
        exact inv_mul_cancel₀ hnorm
      have hm : z • v ∈ S := ⟨by simpa [Metric.mem_sphere,dist_zero_right] using hz,scale z v hv⟩
      apply hi
      refine ⟨(p,⟨z • v,hm⟩),?_,rfl⟩
      change F p (z • v)=0
      rw [map_smul,hf,smul_zero]
  rw [he]
  exact hp.isOpen_compl

#print axioms open_kernel_avoids_cone
end RectangularH3.Contact
