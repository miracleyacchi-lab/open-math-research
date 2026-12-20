import BandWindow0ExactGlue
import Mathlib.Data.Matrix.Block
namespace RectangularH3.LowDeficit.BAND
open Matrix

private theorem unit_lower_mulVec_injective {K I J : Type*} [Ring K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (C : Matrix J I K) :
    Function.Injective (fromBlocks (1 : Matrix I I K) (0 : Matrix I J K) C (1 : Matrix J J K)).mulVec := by
  intro x y h
  rw [fromBlocks_mulVec,fromBlocks_mulVec] at h
  simp only [one_mulVec,zero_mulVec,add_zero] at h
  have hL : x ∘ Sum.inl = y ∘ Sum.inl := by
    funext i
    exact congrFun h (Sum.inl i)
  funext q
  cases q with
  | inl i => exact congrFun hL i
  | inr j =>
    have hj := congrFun h (Sum.inr j)
    change (C.mulVec (x ∘ Sum.inl)) j + x (Sum.inr j) =
      (C.mulVec (y ∘ Sum.inl)) j + y (Sum.inr j) at hj
    rw [hL] at hj
    exact add_left_cancel hj

def win0PivotSplit : Fin 15 ⊕ Fin 9 ≃ Fin 24 := finSumFinEquiv

/-- Reuse the verified top 15 rows. The other nine rows need only their
right corner; the bottom-left block is not tested. -/
theorem win0_pivot_mulVec_injective_of_corner
    (hTop : ∀ (i : Fin 15) (j : Fin 24),
      (win0L * win0A) (win0PivotSplit (.inl i)) (win0Split (.inl j)) =
      (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) (win0PivotSplit (.inl i)) j)
    (hCorner : ∀ i j : Fin 9,
      (win0L * win0A) (win0PivotSplit (.inr i)) (win0Split (.inl (win0PivotSplit (.inr j)))) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) i j) :
    Function.Injective (win0A.submatrix id (fun j : Fin 24 => win0Split (.inl j))).mulVec := by
  let P := win0A.submatrix id (fun j : Fin 24 => win0Split (.inl j))
  let B := win0L * P
  let e := win0PivotSplit
  have hEq : B = (win0L * win0A).submatrix id (fun j : Fin 24 => win0Split (.inl j)) := by rfl
  have he : B.submatrix e e = fromBlocks 1 0
      (B.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)) 1 := by
    ext (i | i) (j | j)
    · rw [submatrix_apply,hEq,submatrix_apply,id_eq,hTop,fromBlocks_apply₁₁]
      simp only [e, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
    · rw [submatrix_apply,hEq,submatrix_apply,id_eq,hTop,fromBlocks_apply₁₂]
      simp only [e, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte,
        Matrix.zero_apply]
    · rfl
    · rw [submatrix_apply,hEq,submatrix_apply,id_eq,fromBlocks_apply₂₂]
      exact hCorner i j
  intro x y h
  have hB : B.mulVec x = B.mulVec y := by
    dsimp only [B]
    rw [← mulVec_mulVec,← mulVec_mulVec,h]
  have h' : (B.submatrix e e).mulVec (x ∘ e) = (B.submatrix e e).mulVec (y ∘ e) := by
    rw [Matrix.submatrix_mulVec_equiv,Matrix.submatrix_mulVec_equiv]
    simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using congrArg (· ∘ e) hB
  rw [he] at h'
  exact e.surjective.injective_comp_right (unit_lower_mulVec_injective _ h')

#print axioms win0_pivot_mulVec_injective_of_corner
end RectangularH3.LowDeficit.BAND
