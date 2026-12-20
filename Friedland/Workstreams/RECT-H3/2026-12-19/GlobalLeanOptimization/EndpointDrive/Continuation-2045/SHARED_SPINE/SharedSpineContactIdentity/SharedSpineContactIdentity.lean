import SharedSpineSelectedFlag
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
open scoped TensorProduct BigOperators

/-- The two actual tensor sums in LIFTS §Contact identity, on the same
third marks z and restricted contact spaces J. -/
theorem contact_tensor_projection {C P S : Type*}
    [AddCommGroup C] [Module ℂ C] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup S] [Module ℂ S] {r : ℕ}
    (z : Fin r → C) (J : Fin r → Submodule ℂ S) (T : C →ₗ[ℂ] P) :
    (T.rTensor S).comp (selectedTerm z J) = selectedTerm (fun i => T (z i)) J := by
  ext v
  simp only [LinearMap.comp_apply, selectedTerm_apply, map_sum, LinearMap.rTensor_tmul]

/-- Tensoring a split injection of complex vector spaces retains its left
inverse. This version avoids the unneeded flat-module import. -/
theorem rTensor_injective_complex {C P S : Type*}
    [AddCommGroup C] [Module ℂ C] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup S] [Module ℂ S] (T : C →ₗ[ℂ] P) (hT : Function.Injective T) :
    Function.Injective (T.rTensor S) := by
  obtain ⟨f,hf⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  have h : (f.rTensor S).comp (T.rTensor S) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hf, LinearMap.rTensor_id]
  intro x y he
  have h' := congrArg (f.rTensor S) he
  exact (LinearMap.congr_fun h x).symm.trans
    (h'.trans (LinearMap.congr_fun h y))

/-- The genuine kernel for the map T ⊗ 1, realized by a splitting in the
original first factor C, not an alternate independently chosen tensor. -/
theorem ker_rTensor_complex {C P S : Type*}
    [AddCommGroup C] [Module ℂ C] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup S] [Module ℂ S] (T : C →ₗ[ℂ] P) :
    LinearMap.ker (T.rTensor S) = LinearMap.range ((LinearMap.ker T).subtype.rTensor S) := by
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict T)
  let A := T.rangeRestrict
  let I := (LinearMap.range T).subtype
  have hIA : I.comp A = T := rfl
  have hAg : A.comp g = LinearMap.id := hg
  let K := LinearMap.ker T
  let B : C →ₗ[ℂ] K := (LinearMap.id - g.comp A).codRestrict K (by
    intro x
    have hx := LinearMap.congr_fun hAg (A x)
    change A (g (A x)) = A x at hx
    change I (A (x-g (A x))) = 0
    rw [map_sub, hx, sub_self, map_zero])
  have hsum : K.subtype.comp B + g.comp A = LinearMap.id := by
    ext x
    change x-g (A x)+g (A x)=x
    exact sub_add_cancel _ _
  apply le_antisymm
  · intro v hv
    have hT := LinearMap.mem_ker.1 hv
    have hzero : A.rTensor S v = 0 := by
      apply rTensor_injective_complex I (LinearMap.range T).injective_subtype
      simpa only [map_zero, ← LinearMap.rTensor_comp_apply, hIA] using hT
    refine ⟨B.rTensor S v,?_⟩
    have hh := LinearMap.congr_fun (congrArg (fun f : C →ₗ[ℂ] C => f.rTensor S) hsum) v
    rw [LinearMap.rTensor_add, LinearMap.add_apply, LinearMap.rTensor_comp_apply,
      LinearMap.rTensor_comp_apply, hzero, map_zero, add_zero, LinearMap.rTensor_id_apply] at hh
    exact hh
  · rintro v ⟨x,rfl⟩
    apply LinearMap.mem_ker.2
    rw [← LinearMap.rTensor_comp_apply]
    have hz : T.comp K.subtype = 0 := by
      ext u
      exact LinearMap.mem_ker.mp u.property
    rw [hz, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- The dimensional step of the original contact identity: the restricted
tensor projection loses exactly (ker T) ⊗ S, not a lower-bound surrogate.
The analytic zero-lift/contact proof must supply hcontain and hzero for
these actual maps. -/
theorem literal_contact_dimension_identity {C P S : Type*}
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    {r m t : ℕ}
    (z : Fin r → C) (J : Fin r → Submodule ℂ S) (T : C →ₗ[ℂ] P)
    (hJ : ∀ i, finrank ℂ (J i) = m)
    (hzero : finrank ℂ (LinearMap.ker (selectedTerm z J)) = t)
    (hcontain :
      LinearMap.range ((LinearMap.ker T).subtype.rTensor S) ≤ LinearMap.range (selectedTerm z J)) :
    r*m = t + finrank ℂ (LinearMap.ker T) * finrank ℂ S +
      finrank ℂ (LinearMap.range (selectedTerm (fun i => T (z i)) J)) := by
  let _ : FiniteDimensional ℂ (C ⊗[ℂ] S) := Module.Finite.of_basis
    ((Module.finBasis ℂ C).tensorProduct (Module.finBasis ℂ S))
  let L := selectedTerm z J
  let M := LinearMap.range L
  let R := (T.rTensor S).domRestrict M
  have hCK : LinearMap.ker (T.rTensor S) =
      LinearMap.range ((LinearMap.ker T).subtype.rTensor S) :=
    ker_rTensor_complex T
  have hK : LinearMap.ker (T.rTensor S) ≤ M := by rw [hCK]; exact hcontain
  have hRi : LinearMap.ker R = (LinearMap.ker (T.rTensor S)).comap M.subtype := by
    ext x; rfl
  have hRk : finrank ℂ (LinearMap.ker R) = finrank ℂ (LinearMap.ker T) * finrank ℂ S := by
    rw [hRi, (Submodule.comapSubtypeEquivOfLe hK).finrank_eq, hCK]
    let B := (LinearMap.ker T).subtype.rTensor S
    have hB : Function.Injective B :=
      rTensor_injective_complex _ (LinearMap.ker T).injective_subtype
    change finrank ℂ (LinearMap.range B) = _
    rw [← (LinearEquiv.ofInjective B hB).finrank_eq, Module.finrank_tensorProduct]
  have hIm : LinearMap.range R = LinearMap.range (selectedTerm (fun i => T (z i)) J) := by
    change LinearMap.range ((T.rTensor S).domRestrict M) = _
    rw [LinearMap.range_domRestrict, ← contact_tensor_projection z J T, LinearMap.range_comp]
  have hLdim : finrank ℂ (∀ i, J i) = r*m := by
    rw [Module.finrank_pi_fintype]
    simp [hJ]
  have hRdim := R.finrank_range_add_finrank_ker
  have hName := L.finrank_range_add_finrank_ker
  rw [hLdim] at hName
  change finrank ℂ M + finrank ℂ (LinearMap.ker L) = r*m at hName
  rw [show LinearMap.ker L = LinearMap.ker (selectedTerm z J) from rfl, hzero] at hName
  rw [hIm,hRk] at hRdim
  omega

#print axioms contact_tensor_projection
#print axioms literal_contact_dimension_identity
end RectangularH3.SharedSpine
