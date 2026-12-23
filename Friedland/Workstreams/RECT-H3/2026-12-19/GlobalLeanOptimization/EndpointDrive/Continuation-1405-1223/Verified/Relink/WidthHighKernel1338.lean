import WidthActiveRow1338
import Mathlib.LinearAlgebra.Matrix.Rank
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

noncomputable def oldZPoly1338 {E A B C F : Type*} (f : F→E) :
    Matrix C F (MvPolynomial (WidthRaw E A B C) ℂ) :=
  fun i j=>X (.inr (.inl (f j,i)))

theorem old_Z_independent_witness1338 {E A B C F : Type*}
    [Fintype C] [Fintype F] (f : F→E) (hf : Function.Injective f)
    (hcard : Fintype.card F≤Fintype.card C) :
    ∃ v : WidthRaw E A B C→ℂ,
      Function.Surjective (((oldZPoly1338 f).map (eval v))ᵀ).mulVec := by
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let Z (e : E) (c : C) : ℂ := if ∃ j : F,e=f j ∧ c=emb j then 1 else 0
  let v : WidthRaw E A B C→ℂ := fun q=>match q with
    | .inr (.inl (e,c))=>Z e c
    | _=>0
  refine ⟨v,surjective_of_unit_preimages1140 _ ?_⟩
  intro j
  refine ⟨Pi.single (emb j) 1,?_⟩
  rw [Matrix.mulVec_single_one]
  funext k
  simp [Matrix.col,Matrix.transpose_apply,Matrix.map_apply,oldZPoly1338,v,Z,
    hf.eq_iff,emb.injective.eq_iff,Pi.single_apply,eq_comm]

/-- The high row has an actual nonzero kernel vector, and this kernel
cannot be supported only on the independent old-edge banks. The
foreign nonzero coefficient is in the original centre labels. -/
theorem high_kernel_actual1338 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ) (i : A)
    (v : WidthRaw E A B C→ℂ)
    (hCard : Fintype.card (RowIndex B C)<Fintype.card (ActiveRowCol1338 inc i))
    (hY : Function.Injective ((oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec)
    (hZ : Function.Injective ((oldZPoly1338 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec) :
    ∃ u : ActiveRowCol1338 inc i→ℂ,
      ((activeRowMatrix1338 inc s i).map (eval v)).mulVec u=0 ∧
      ∃ j : {j : A // j≠i},u (.inr (.inr j))≠0 := by
  classical
  let M := (activeRowMatrix1338 inc s i).map (eval v)
  have hn : ¬ Function.Injective M.mulVec := by
    intro hin
    have hr : M.rank=Fintype.card (ActiveRowCol1338 inc i) := by
      change Module.finrank ℂ (LinearMap.range M.mulVecLin)=_
      rw [LinearMap.finrank_range_of_inj hin,Module.finrank_fintype_fun_eq_card]
    have hb := Matrix.rank_le_card_height M
    omega
  have hn' : ∃ x y, M.mulVec x=M.mulVec y ∧ x≠y := by
    by_contra! hh
    apply hn
    intro x y hxy
    exact hh x y hxy
  obtain ⟨x,y,hxy,hne⟩ := hn'
  let u := x-y
  have hu : M.mulVec u=0 := by rw [show u=x-y by rfl,Matrix.mulVec_sub,hxy,sub_self]
  have hu' : u≠0 := sub_ne_zero.mpr hne
  refine ⟨u,hu,?_⟩
  by_contra! hF
  have hy : ((oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec
      (fun e=>u (.inl e))=0 := by
    funext b
    have hh := congrFun hu (.inl b)
    simp only [M,activeRowMatrix1338,Matrix.mulVec,dotProduct,Matrix.map_apply,
      Matrix.submatrix_apply,id_eq,activeRowEmbed1338,Fintype.sum_sum_type,
      rowMatrix1140,map_zero,zero_mul,Finset.sum_const_zero,add_zero,
      hF,mul_zero] at hh
    simpa [Matrix.mulVec,dotProduct,Matrix.map_apply,oldYPoly1302,Subtype.property] using hh
  have hz : ((oldZPoly1338 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec
      (fun e=>u (.inr (.inl e)))=0 := by
    funext c
    have hh := congrFun hu (.inr (.inl c))
    simp only [M,activeRowMatrix1338,Matrix.mulVec,dotProduct,Matrix.map_apply,
      Matrix.submatrix_apply,id_eq,activeRowEmbed1338,Fintype.sum_sum_type,
      rowMatrix1140,map_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero,
      hF,mul_zero] at hh
    simpa [Matrix.mulVec,dotProduct,Matrix.map_apply,oldZPoly1338,Subtype.property] using hh
  have hy' := hY (hy.trans (Matrix.mulVec_zero _).symm)
  have hz' := hZ (hz.trans (Matrix.mulVec_zero _).symm)
  apply hu'
  funext j
  rcases j with e|e|j
  · exact congrFun hy' e
  · exact congrFun hz' e
  · exact hF j

#print axioms old_Z_independent_witness1338
#print axioms high_kernel_actual1338
end RectangularH3.WidthStep
