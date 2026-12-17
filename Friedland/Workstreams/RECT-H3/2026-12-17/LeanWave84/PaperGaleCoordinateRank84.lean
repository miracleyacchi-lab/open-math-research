import PaperGaleFlatten84
import PaperGaleMaxRank84
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The explicit Gale coordinate matrix has exactly the rank of the
original operator on fixed marked spaces. -/
namespace RectangularH3.Paper
open Matrix Module
variable {K I E H : Type*} [Field K] [Fintype I] [Fintype E] [Fintype H]
variable {J : I → Type*} [∀ i, Fintype (J i)]

def flattenRows84 : (H → E → K) ≃ₗ[K] (H × E → K) where
  toFun x a := x a.1 a.2
  invFun x h e := x (h,e)
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_,_⟩ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def flattenBasis84 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) : (∀ i, L i) ≃ₗ[K] ((Σ i, J i) → K) where
  toFun u d := (b d.1).repr (u d.1) d.2
  invFun x i := (b i).equivFun.symm (fun j => x ⟨i,j⟩)
  left_inv u := funext fun i => (b i).equivFun.symm_apply_apply (u i)
  right_inv x := funext fun ⟨i,j⟩ =>
    congrFun ((b i).equivFun.apply_symm_apply (fun j => x ⟨i,j⟩)) j
  map_add' x y := by
    funext d
    change (b d.1).repr (x d.1+y d.1) d.2 = _
    rw [map_add]
    rfl
  map_smul' a x := by
    funext d
    change (b d.1).repr (a • x d.1) d.2 = _
    rw [map_smul]
    rfl

omit [Fintype E] [Fintype H] in
theorem galeCoord_rank84 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (G : Matrix H I K) :
    (galeCoord84 (fun i j => (b i j : E → K)) G).rank =
      finrank K (LinearMap.range (galeLabels83 G L)) := by
  let M := galeCoord84 (fun i j => (b i j : E → K)) G
  let R := flattenRows84 (K:=K) (H:=H) (E:=E)
  let B := flattenBasis84 L b
  have he : M.mulVecLin = R.toLinearMap.comp ((galeLabels83 G L).comp B.symm.toLinearMap) := by
    apply LinearMap.ext
    intro u
    have h := galeCoord_apply84 L b G (B.symm u)
    change M.mulVecLin (B (B.symm u)) = R (galeLabels83 G L (B.symm u)) at h
    rwa [B.apply_symm_apply] at h
  unfold Matrix.rank
  change finrank K (LinearMap.range M.mulVecLin) = _
  rw [he,LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ B.symm.range, LinearEquiv.finrank_map_eq]

theorem galeCoord_max84 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) :
    ∃ G : Matrix H I K, ∀ D : Matrix H I K,
      (galeCoord84 (fun i j => (b i j : E → K)) D).rank ≤
        (galeCoord84 (fun i j => (b i j : E → K)) G).rank := by
  obtain ⟨G,hG⟩ := exists_fixed_gale_max84 (H:=H) L
  refine ⟨G,fun D => ?_⟩
  rw [galeCoord_rank84 L b D,galeCoord_rank84 L b G]
  exact hG D

#print axioms galeCoord_rank84
#print axioms galeCoord_max84
end RectangularH3.Paper
