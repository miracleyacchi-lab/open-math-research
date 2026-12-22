import StarGenericOpen0411

namespace RectangularH3.StarBlocks0338
open Matrix
open scoped BigOperators

def bEquiv (b n : ℕ) : B b n ≃ Fin (b+n*2) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def sEquiv (r n : ℕ) : S r n ≃ Fin (r+n*5) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

theorem submatrix_equiv_surj {F R C R' C' : Type*} [Field F] [Fintype C] [Fintype C']
    (A : Matrix R C F) (e : R'≃R) (f : C'≃C) (h : Function.Surjective A.mulVec) :
    Function.Surjective (A.submatrix e f).mulVec := by
  intro t
  obtain ⟨v,hv⟩ := h (t ∘ e.symm)
  refine ⟨v ∘ f,?_⟩
  rw [Matrix.submatrix_mulVec_equiv]
  have hf : (v ∘ f) ∘ f.symm = v := by funext x;simp
  rw [hf,hv]
  funext x
  simp

theorem grid_of_physical {b c r n} (P : Marks b c r n ℂ)
    (h : Function.Surjective (phys P).mulVec) :
    GridSpan 5 (b+n*2) (c+n*2) (r+n*5) := by
  let eb := (bEquiv b n).symm
  let ec := (bEquiv c n).symm
  let er := (sEquiv r n).symm
  let et := Equiv.prodCongr (Equiv.refl (Fin 5)) (Equiv.prodCongr eb ec)
  let ea := Equiv.prodCongr er (Equiv.sumCongr (Equiv.refl (Fin 5)) (Equiv.sumCongr eb ec))
  let X t i := gx P (er t) i
  let Y t j := gy P (er t) (eb j)
  let Z t k := gz P (er t) (ec k)
  have he : (phys P).submatrix et ea=tangentMatrix X Y Z := by
    ext ⟨i,j,k⟩ ⟨t,s|s|s⟩ <;>
      simp [et,ea,X,Y,Z,phys,tangentMatrix,Matrix.submatrix_apply]
  apply grid_of_complex
  refine complexSpan_of_tangent_matrix X Y Z ?_
  exact he ▸ submatrix_equiv_surj (phys P) et ea h

theorem grid_of_common_star {b c r n} (h : ∀ j : Tag n,∃ P : Marks b c r n ℂ,
    Function.Surjective ((phys P).submatrix (row j) (col j)).mulVec) :
    GridSpan 5 (b+n*2) (c+n*2) (r+n*5) := by
  obtain ⟨P,hP⟩ := common_physical h
  exact grid_of_physical P hP

#print axioms grid_of_physical
#print axioms grid_of_common_star
end RectangularH3.StarBlocks0338
