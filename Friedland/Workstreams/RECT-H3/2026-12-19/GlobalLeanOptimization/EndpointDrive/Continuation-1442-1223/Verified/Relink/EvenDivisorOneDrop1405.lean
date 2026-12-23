import EvenDivisorLineBudget1405
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix

noncomputable def ordinaryFirstCondition1405 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {k : ℕ} (D : Submodule ℂ (V →ₗ[ℂ] (Fin k→ℂ)))
    (P : W →ₗ[ℂ] (Fin k→ℂ)) (x:V) (y:W) : D →ₗ[ℂ] ℂ where
  toFun F:=dotProduct (F.val x) (P y)
  map_add' F G:=by simp [LinearMap.add_apply,add_dotProduct]
  map_smul' c F:=by simp [LinearMap.smul_apply,smul_dotProduct]

/-- The ordinary one-point elimination used after the common-line
alternative (and at dimension one) in V24 §6.160. The row is an actual
P y evaluation on the same current solution space. -/
theorem ordinary_one_drop1405 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {k : ℕ} (D : Submodule ℂ (V →ₗ[ℂ] (Fin k→ℂ)))
    (P : W →ₗ[ℂ] (Fin k→ℂ)) (hP:Function.Surjective P)
    (hD:0<Module.finrank ℂ D) :
    ∃ x y, Module.finrank ℂ (LinearMap.ker (ordinaryFirstCondition1405 D P x y))+1=
      Module.finrank ℂ D := by
  classical
  obtain ⟨F,hF⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=ℂ) (M:=D)).mp hD
  have hx : ∃ x i,F.val x i≠0 := by
    by_contra! h
    apply hF
    apply Subtype.ext
    ext x i
    exact h x i
  obtain ⟨x,i,hi⟩:=hx
  obtain ⟨y,hy⟩:=hP (Pi.single i 1)
  let A:=ordinaryFirstCondition1405 D P x y
  have hAF:A F≠0 := by
    change dotProduct (F.val x) (P y)≠0
    rw [hy,dotProduct_single_one]
    exact hi
  have hS:Function.Surjective A := by
    intro z
    refine ⟨(z/(A F)) • F,?_⟩
    rw [map_smul]
    change z/(A F)*A F=z
    exact div_mul_cancel₀ z hAF
  have hdim:=LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=↥D) A
  rw [LinearMap.range_eq_top.mpr hS,finrank_top,Module.finrank_self] at hdim
  refine ⟨x,y,?_⟩
  change Module.finrank ℂ (LinearMap.ker A)+1=Module.finrank ℂ D
  omega
#print axioms ordinaryFirstCondition1405
#print axioms ordinary_one_drop1405
end RectangularH3.EvenDivisor
