import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! V24 §8.51, exceptional branch B_j>0: Y kills exactly D_*W' within
the original basic bank, not just an unrelated quotient of equal dimension. -/
namespace RectangularH3.X2

open LinearMap
variable {k E V : Type*} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
  [FiniteDimensional k E] [FiniteDimensional k V]

private theorem exists_onto_injective_on_0134
    (S : Submodule k E)
    (hsmall : Module.finrank k S ≤ Module.finrank k V)
    (hlarge : Module.finrank k V ≤ Module.finrank k E) :
    ∃ Y : E →ₗ[k] V, Function.Surjective Y ∧ Function.Injective (Y.comp S.subtype) := by
  classical
  obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp hsmall
  let T := LinearMap.range i
  have hT : Module.finrank k T = Module.finrank k S := LinearMap.finrank_range_of_inj hi
  obtain ⟨Sc,hSc⟩ := S.exists_isCompl
  obtain ⟨Tc,hTc⟩ := T.exists_isCompl
  have hd₁ := Submodule.finrank_add_eq_of_isCompl hSc
  have hd₂ := Submodule.finrank_add_eq_of_isCompl hTc
  have hc : Module.finrank k Tc ≤ Module.finrank k Sc := by omega
  obtain ⟨m,hm⟩ := finrank_le_iff_exists_linearMap.mp hc
  obtain ⟨q,hq⟩ := m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hm)
  have hqs : Function.Surjective q := fun x => ⟨m x,LinearMap.congr_fun hq x⟩
  let Y := LinearMap.ofIsCompl hSc i (Tc.subtype.comp q)
  have hYr : LinearMap.range Y = ⊤ := by
    rw [LinearMap.range_ofIsCompl, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hqs)]
    simpa [T] using hTc.sup_eq_top
  refine ⟨Y, LinearMap.range_eq_top.mp hYr, ?_⟩
  intro a b h
  change Y (a : E) = Y (b : E) at h
  rw [LinearMap.ofIsCompl_apply_left,LinearMap.ofIsCompl_apply_left] at h
  exact hi h

theorem exceptional_basic_projection_0134
    (basic S : Submodule k E) (hS : S ≤ basic)
    (hsmall : Module.finrank k basic - Module.finrank k S ≤ Module.finrank k V)
    (hlarge : Module.finrank k V ≤ Module.finrank k E - Module.finrank k S) :
    ∃ Y : E →ₗ[k] V, Function.Surjective Y ∧
      LinearMap.ker (Y.comp basic.subtype) = S.comap basic.subtype ∧
      Module.finrank k (basic.map Y) = Module.finrank k basic - Module.finrank k S := by
  classical
  let A : Submodule k (E ⧸ S) := basic.map S.mkQ
  have hker : LinearMap.ker (S.mkQ.comp basic.subtype) = S.comap basic.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hdim (F : E →ₗ[k] V) (hF : LinearMap.ker (F.comp basic.subtype) = S.comap basic.subtype) :
      Module.finrank k (basic.map F) = Module.finrank k basic - Module.finrank k S := by
    have hh := (F.comp basic.subtype).finrank_range_add_finrank_ker
    rw [LinearMap.range_comp, Submodule.range_subtype, hF,
      (Submodule.comapSubtypeEquivOfLe hS).finrank_eq] at hh
    omega
  have hA : Module.finrank k A = Module.finrank k basic - Module.finrank k S := by
    have hh := (S.mkQ.comp basic.subtype).finrank_range_add_finrank_ker
    rw [LinearMap.range_comp, Submodule.range_subtype, hker,
      (Submodule.comapSubtypeEquivOfLe hS).finrank_eq] at hh
    change Module.finrank k A + Module.finrank k S = Module.finrank k basic at hh
    omega
  have hV : Module.finrank k V ≤ Module.finrank k (E ⧸ S) := by
    rwa [Submodule.finrank_quotient]
  obtain ⟨Y₀,hY₀s,hY₀i⟩ := exists_onto_injective_on_0134 (V := V) A (by rw [hA]; exact hsmall) hV
  let Y := Y₀.comp S.mkQ
  have hY : LinearMap.ker (Y.comp basic.subtype) = S.comap basic.subtype := by
    rw [← hker]
    ext x
    let z : A := ⟨S.mkQ x,⟨x,x.2,rfl⟩⟩
    change Y₀ z = 0 ↔ S.mkQ x = 0
    constructor
    · intro h
      have hz : z = 0 := hY₀i (by simpa using h)
      exact congrArg Subtype.val hz
    · intro h
      change Y₀ (S.mkQ x) = 0
      rw [h, map_zero]
  exact ⟨Y,hY₀s.comp S.mkQ_surjective,hY,hdim Y hY⟩
#print axioms exceptional_basic_projection_0134
end RectangularH3.X2
