import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.X2
open Matrix Module Submodule LinearMap
variable {K N A S I : Type*} [Field K]
variable [Fintype N] [Fintype A] [Fintype S] [DecidableEq N] [DecidableEq (A ⊕ S)]

omit [DecidableEq N] in
theorem x2_ordinary_complement_block0258
    (Y : Matrix N S K) (hY : Function.Injective Y.mulVecLin) (e : N ≃ A ⊕ S) :
    ∃ G : Matrix N A K, ((Matrix.fromCols G Y).submatrix e.symm _root_.id).det ≠ 0 := by
  classical
  obtain ⟨U,hU⟩ := Y.mulVecLin.range.exists_isCompl
  have hYS : finrank K Y.mulVecLin.range=Fintype.card S := by
    rw [LinearMap.finrank_range_of_inj hY,Module.finrank_fintype_fun_eq_card]
  have hdim := Submodule.finrank_add_eq_of_isCompl hU
  rw [hYS,Module.finrank_fintype_fun_eq_card,Fintype.card_congr e,Fintype.card_sum] at hdim
  have hUA : finrank K U=Fintype.card A := by omega
  let E : (A→K) ≃ₗ[K] U := LinearEquiv.ofFinrankEq _ _
    ((Module.finrank_fintype_fun_eq_card K).trans hUA.symm)
  let L := U.subtype.comp E.toLinearMap
  let G := LinearMap.toMatrix' L
  have hG : G.mulVecLin=L := by
    apply LinearMap.ext
    intro z
    exact LinearMap.toMatrix'_mulVec L z
  let M := (Matrix.fromCols G Y).submatrix e.symm _root_.id
  have hsurj : Function.Surjective M.mulVec := by
    intro z
    let v : N→K := z ∘ e
    have hv : v ∈ Y.mulVecLin.range ⊔ U := by rw [hU.sup_eq_top]; exact trivial
    obtain ⟨w,hw,u,hu,he⟩ := Submodule.mem_sup.mp hv
    obtain ⟨s,hs⟩ := hw
    obtain ⟨a,ha⟩ := E.surjective ⟨u,hu⟩
    have hLa : G.mulVec a=u := by
      change G.mulVecLin a=u
      rw [hG]
      exact congrArg Subtype.val ha
    have hf : (Matrix.fromCols G Y).mulVec (Sum.elim a s)=v := by
      rw [Matrix.fromCols_mulVec_sumElim,hLa]
      change u + Y.mulVecLin s = v
      rw [hs,add_comm]
      exact he
    refine ⟨Sum.elim a s,?_⟩
    funext r
    change (Matrix.fromCols G Y).mulVec (Sum.elim a s) (e.symm r)=z r
    rw [hf]
    exact congrArg z (e.apply_symm_apply r)
  exact ⟨G,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj))⟩

omit [Fintype N] [DecidableEq N] in
theorem x2_ordinary_block_projection0258
    (G : Matrix N A K) (Y : Matrix N S K) (e : N ≃ A ⊕ S)
    (P : (N→K)→ₗ[K](I→K)) (hp : Function.Surjective P)
    (hker : P.ker=G.mulVecLin.range)
    (hd : ((Matrix.fromCols G Y).submatrix e.symm _root_.id).det ≠ 0) :
    Function.Surjective (P.comp Y.mulVecLin) := by
  let M := (Matrix.fromCols G Y).submatrix e.symm _root_.id
  have hM : Function.Surjective M.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd))
  intro z
  obtain ⟨w,hw⟩ := hp z
  obtain ⟨v,hv⟩ := hM (w ∘ e.symm)
  have h : (Matrix.fromCols G Y).mulVec v=w := by
    funext r
    have hr := congrFun hv (e r)
    change (Matrix.fromCols G Y).mulVec v (e.symm (e r))=w (e.symm (e r)) at hr
    simpa only [e.symm_apply_apply] using hr
  have hz : P (G.mulVecLin (v ∘ Sum.inl))=0 :=
    LinearMap.mem_ker.mp (hker.symm ▸ LinearMap.mem_range_self G.mulVecLin (v ∘ Sum.inl))
  rw [Matrix.fromCols_mulVec] at h
  have hP := congrArg P h
  change P (G.mulVecLin (v ∘ Sum.inl) + Y.mulVecLin (v ∘ Sum.inr)) = P w at hP
  rw [map_add,hz,zero_add,hw] at hP
  exact ⟨v ∘ Sum.inr,hP⟩
#print axioms x2_ordinary_complement_block0258
#print axioms x2_ordinary_block_projection0258
end RectangularH3.X2
