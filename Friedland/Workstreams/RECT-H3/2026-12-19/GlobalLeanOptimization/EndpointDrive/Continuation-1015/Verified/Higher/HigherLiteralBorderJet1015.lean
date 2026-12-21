import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection

namespace RectangularH3.LowDeficit
open Module LinearMap
noncomputable section

variable {U D C V : Type*}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup V] [Module ℂ V]

/-- The projected-kernel annihilator has an exact first-order lift on
the same tangent domain as the border.  The two image conditions are
the first-order rank guards of M and of the actual stacked border
(M;X), with the original velocity projection X fixed. -/
theorem higher_literal_border_first_jet1015
    (M : D →ₗ[ℂ] C) (X : D →ₗ[ℂ] V) (dM : U →ₗ[ℂ] (D →ₗ[ℂ] C))
    (hM : ∀ u v, v ∈ LinearMap.ker M → dM u v ∈ LinearMap.range M)
    (hMX : ∀ u v, v ∈ LinearMap.ker M → X v = 0 →
      (dM u v,0) ∈ LinearMap.range (M.prod X)) :
    let S := (LinearMap.ker M).map X
    let Z := S.dualAnnihilator
    ∃ (Q : Z →ₗ[ℂ] Dual ℂ C) (dZ : U →ₗ[ℂ] (Z →ₗ[ℂ] (Dual ℂ V ⧸ Z))),
      (∀ z v, Q z (M v) = z.val (X v)) ∧
      (∀ u z, ∃ (z' : Dual ℂ V) (q' : Dual ℂ C), dZ u z = Z.mkQ z' ∧
        ∀ v, z' (X v) = Q z (dM u v) + q' (M v)) ∧
      ∀ u z (q : Dual ℂ C) (z' : Dual ℂ V), (∀ v, q (M v) = z.val (X v)) →
        (∀ v ∈ LinearMap.ker M, z' (X v) = q (dM u v)) → dZ u z = Z.mkQ z' := by
  classical
  dsimp only
  let S := (LinearMap.ker M).map X
  let Z := S.dualAnnihilator
  let r := X.dualMap.comp Z.subtype
  have hr (z : Z) : r z ∈ LinearMap.range M.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    exact (Submodule.mem_dualAnnihilator _).mp z.property _ (Submodule.mem_map_of_mem hv)
  let r' := r.codRestrict (LinearMap.range M.dualMap) hr
  let : Module.Free ℂ (LinearMap.range M.dualMap) :=
    Module.Free.of_divisionRing ℂ (LinearMap.range M.dualMap)
  let : Module.Projective ℂ (LinearMap.range M.dualMap) := Module.Projective.of_free
  obtain ⟨ι,hι⟩ := M.dualMap.rangeRestrict.exists_rightInverse_of_surjective
    M.dualMap.range_rangeRestrict
  let Q := ι.comp r'
  have hQ (z : Z) (v : D) : Q z (M v) = z.val (X v) := by
    have h := congrArg Subtype.val (LinearMap.congr_fun hι (r' z))
    exact LinearMap.congr_fun h v
  let Xr : LinearMap.ker M →ₗ[ℂ] S :=
    (X.comp (LinearMap.ker M).subtype).codRestrict S
      (fun v => Submodule.mem_map_of_mem v.property)
  have hx : LinearMap.range Xr = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨s,hs⟩
    obtain ⟨v,hv,rfl⟩ := hs
    exact ⟨⟨v,hv⟩,rfl⟩
  obtain ⟨l,hl⟩ := Xr.exists_rightInverse_of_surjective hx
  have hlX (s : S) : X (l s).val = s.val :=
    congrArg Subtype.val (LinearMap.congr_fun hl s)
  let F : U →ₗ[ℂ] (Z →ₗ[ℂ] Dual ℂ S) :=
    { toFun := fun u =>
        { toFun := fun z => (Q z).comp ((dM u).comp ((LinearMap.ker M).subtype.comp l))
          map_add' := by
            intro z w
            ext s
            change Q (z+w) (dM u (l s).val) =
              Q z (dM u (l s).val) + Q w (dM u (l s).val)
            rw [map_add,LinearMap.add_apply]
          map_smul' := by
            intro a z
            ext s
            change Q (a • z) (dM u (l s).val) = a • Q z (dM u (l s).val)
            rw [map_smul,LinearMap.smul_apply] }
      map_add' := by
        intro u v
        ext z s
        change Q z (dM (u+v) (l s).val) = Q z (dM u (l s).val) + Q z (dM v (l s).val)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro a u
        ext z s
        change Q z (dM (a • u) (l s).val) = a • Q z (dM u (l s).val)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  let dZ := (LinearMap.llcomp ℂ Z _ _ (Subspace.quotAnnihilatorEquiv S).symm.toLinearMap).comp F
  refine ⟨Q,dZ,hQ,?_,?_⟩
  · intro u z
    let z' := Subspace.dualLift S (F u z)
    have hrec (v : D) (hv : v ∈ LinearMap.ker M) : z' (X v) = Q z (dM u v) := by
      let s : S := ⟨X v,Submodule.mem_map_of_mem hv⟩
      have hz : z' (X v) = F u z s := Subspace.dualLift_of_subtype s
      change z' (X v) = Q z (dM u (l s).val) at hz
      rw [hz]
      have hk : v-(l s).val ∈ LinearMap.ker M := (LinearMap.ker M).sub_mem hv (l s).property
      have hkX : X (v-(l s).val) = 0 := by
        rw [map_sub,hlX]
        exact sub_self _
      obtain ⟨w,hw⟩ := hMX u (v-(l s).val) hk hkX
      have hwm : M w = dM u (v-(l s).val) := congrArg Prod.fst hw
      have hwx : X w = 0 := congrArg Prod.snd hw
      have hzv : Q z (dM u (v-(l s).val)) = 0 := by rw [← hwm,hQ,hwx,map_zero]
      rw [map_sub,map_sub,sub_eq_zero] at hzv
      exact hzv.symm
    let gap := z'.comp X - (Q z).comp (dM u)
    have hg : gap ∈ LinearMap.range M.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro v hv
      change z' (X v) - Q z (dM u v) = 0
      rw [hrec v hv,sub_self]
    obtain ⟨q',hq'⟩ := hg
    refine ⟨z',q',?_,fun v => ?_⟩
    · apply (Subspace.quotAnnihilatorEquiv S).injective
      change (Subspace.quotAnnihilatorEquiv S)
        ((Subspace.quotAnnihilatorEquiv S).symm (F u z)) =
          (Subspace.quotAnnihilatorEquiv S) (Z.mkQ z')
      rw [LinearEquiv.apply_symm_apply]
      rw [show (Subspace.quotAnnihilatorEquiv S) (Z.mkQ z') = S.dualRestrict z' from
        Subspace.quotAnnihilatorEquiv_apply S z']
      ext s
      exact (Subspace.dualLift_of_subtype s).symm
    · have hv := LinearMap.congr_fun hq' v
      change q' (M v) = z' (X v) - Q z (dM u v) at hv
      rw [hv,add_comm,sub_add_cancel]
  · intro u z q z' hq hz
    apply (Subspace.quotAnnihilatorEquiv S).injective
    change (Subspace.quotAnnihilatorEquiv S)
      ((Subspace.quotAnnihilatorEquiv S).symm (F u z)) =
        (Subspace.quotAnnihilatorEquiv S) (Z.mkQ z')
    rw [LinearEquiv.apply_symm_apply]
    rw [show (Subspace.quotAnnihilatorEquiv S) (Z.mkQ z') = S.dualRestrict z' from
      Subspace.quotAnnihilatorEquiv_apply S z']
    ext s
    change Q z (dM u (l s).val) = z' s.val
    obtain ⟨v,hv⟩ := hM u (l s).val (l s).property
    have hh := hz (l s).val (l s).property
    rw [hlX,←hv,hq] at hh
    rw [←hv,hQ]
    exact hh.symm

#print axioms higher_literal_border_first_jet1015
end
end RectangularH3.LowDeficit
