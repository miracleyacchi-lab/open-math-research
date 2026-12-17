import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Prescribing active and inactive middle projections on one owner
space does not overdetermine the partial target map. Codimension
and the actual nonzero projected list supply an onto extension. -/
namespace RectangularH3.FirstAxes.SixOne
open LinearMap Submodule
noncomputable section
variable {F U V B : Type*} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
variable [AddCommGroup B] [Module F B]

theorem exists_linear_surj_finrank [FiniteDimensional F U] [FiniteDimensional F V]
    (h : Module.finrank F V≤Module.finrank F U) :
    ∃ T : U→ₗ[F] V,Function.Surjective T := by
  classical
  let eU := (Module.finBasis F U).equivFun
  let eV := (Module.finBasis F V).equivFun
  let inc : Fin (Module.finrank F V) → Fin (Module.finrank F U) := Fin.castLE h
  have hi : Function.Injective inc := Fin.castLE_injective h
  let P := (eV.symm.toLinearMap).comp ((LinearMap.funLeft F F inc).comp eU.toLinearMap)
  refine ⟨P,fun y => ?_⟩
  let f := Function.extend inc (eV y) (fun _ => 0)
  refine ⟨eU.symm f,?_⟩
  change eV.symm ((eU (eU.symm f)) ∘ inc)=y
  rw [eU.apply_symm_apply]
  have hf : f ∘ inc=eV y := by
    funext i
    change Function.extend inc (eV y) (fun _ => (0:F)) (inc i)=eV y i
    exact hi.extend_apply (eV y) (fun _ => 0) i
  rw [hf,eV.symm_apply_apply]

theorem active_partial_map_extends_onto
    [FiniteDimensional F B] [FiniteDimensional F V]
    (S : Submodule F B) (Y : S→ₗ[F] V) (hY : Y≠0)
    (hdim : Module.finrank F V+Module.finrank F S ≤ Module.finrank F B+1) :
    ∃ P : B→ₗ[F] V,Function.Surjective P ∧ P.comp S.subtype=Y := by
  classical
  obtain ⟨S',hS⟩ := S.exists_isCompl
  obtain ⟨R',hR⟩ := (LinearMap.range Y).exists_isCompl
  have hB := Submodule.finrank_add_eq_of_isCompl hS
  have hV := Submodule.finrank_add_eq_of_isCompl hR
  have hpos : 0<Module.finrank F (LinearMap.range Y) := by
    by_contra! hh
    have hz : Module.finrank F (LinearMap.range Y)=0 := by omega
    exact hY (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
  have hle : Module.finrank F R'≤Module.finrank F S' := by omega
  obtain ⟨T,hT⟩ := exists_linear_surj_finrank (F:=F) hle
  let E := S.prodEquivOfIsCompl S' hS
  let EV := (LinearMap.range Y).prodEquivOfIsCompl R' hR
  let P := (Y.coprod (R'.subtype.comp T)).comp E.symm.toLinearMap
  refine ⟨P,?_,?_⟩
  · intro z
    let d := EV.symm z
    obtain ⟨s,hs⟩ := LinearMap.mem_range.mp d.1.property
    obtain ⟨s',hs'⟩ := hT d.2
    refine ⟨E (s,s'),?_⟩
    change Y (E.symm (E (s,s'))).1+
        (T (E.symm (E (s,s'))).2).val=z
    rw [E.symm_apply_apply]
    change Y s+(T s').val=z
    rw [hs,hs']
    exact EV.apply_symm_apply z
  · apply LinearMap.ext
    intro s
    change Y (E.symm s.val).1+(T (E.symm s.val).2).val=Y s
    have hE : E.symm s.val=(s,0) := Submodule.prodEquivOfIsCompl_symm_apply_left S S' hS s
    rw [hE]
    simp

#print axioms active_partial_map_extends_onto
end
end RectangularH3.FirstAxes.SixOne
