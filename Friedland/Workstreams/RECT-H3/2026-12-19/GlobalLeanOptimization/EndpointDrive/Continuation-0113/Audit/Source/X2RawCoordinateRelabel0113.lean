import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Finset.Image

/-! Coordinate covariance used by §8.49–51. Relabeling changes all of
the basis, diagonals and coefficient subspaces. The image in the fixed
ambient space, not merely its dimension, is invariant. -/
namespace RectangularH3.X2

variable {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V]

def coordRelabel (σ : Equiv.Perm ι) : (ι → K) ≃ₗ[K] (ι → K) where
  toFun x j := x (σ.symm j)
  invFun x j := x (σ j)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinateDiagonal (d : ι → K) : (ι → K) →ₗ[K] (ι → K) where
  toFun x j := d j * x j
  map_add' x y := by funext j; exact mul_add _ _ _
  map_smul' a x := by funext j; exact mul_left_comm (d j) a (x j)

def relabeledBasis (σ : Equiv.Perm ι) (Y : (ι → K) →ₗ[K] V) :
    (ι → K) →ₗ[K] V :=
  Y.comp (coordRelabel (K:=K) σ).symm.toLinearMap

theorem relabel_diagonal_comp_0113 (σ : Equiv.Perm ι) (d : ι → K) :
    (coordinateDiagonal (d ∘ σ.symm)).comp (coordRelabel (K:=K) σ).toLinearMap =
    (coordRelabel (K:=K) σ).toLinearMap.comp (coordinateDiagonal d) := by
  apply LinearMap.ext
  intro x
  funext j
  rfl

theorem relabel_basis_comp_0113 (σ : Equiv.Perm ι) (Y : (ι → K) →ₗ[K] V) :
    (relabeledBasis σ Y).comp (coordRelabel (K:=K) σ).toLinearMap = Y := by
  apply LinearMap.ext
  intro x
  show Y ((coordRelabel (K:=K) σ).symm ((coordRelabel (K:=K) σ) x)) = Y x
  rw [LinearEquiv.symm_apply_apply]

theorem relabeled_original_image_0113 (σ : Equiv.Perm ι)
    (Y : (ι → K) →ₗ[K] V) (W : Submodule K (ι → K)) :
    (W.map (coordRelabel (K:=K) σ).toLinearMap).map (relabeledBasis σ Y) = W.map Y := by
  rw [← Submodule.map_comp,relabel_basis_comp_0113]

theorem relabeled_diagonal_image_0113 (σ : Equiv.Perm ι)
    (Y : (ι → K) →ₗ[K] V) (d : ι → K) (W : Submodule K (ι → K)) :
    ((W.map (coordRelabel (K:=K) σ).toLinearMap).map
      (coordinateDiagonal (d ∘ σ.symm))).map (relabeledBasis σ Y) =
    (W.map (coordinateDiagonal d)).map Y := by
  let E := (coordRelabel (K:=K) σ).toLinearMap
  have hW : (W.map E).map (coordinateDiagonal (d ∘ σ.symm)) =
      (W.map (coordinateDiagonal d)).map E := by
    calc
      _ = W.map ((coordinateDiagonal (d ∘ σ.symm)).comp E) :=
        (Submodule.map_comp E (coordinateDiagonal (d ∘ σ.symm)) W).symm
      _ = W.map (E.comp (coordinateDiagonal d)) := by
        exact congrArg (fun L => W.map L) (relabel_diagonal_comp_0113 σ d)
      _ = _ := Submodule.map_comp (coordinateDiagonal d) E W
  rw [show ((W.map (coordRelabel (K:=K) σ).toLinearMap).map
      (coordinateDiagonal (d ∘ σ.symm))) = (W.map (coordinateDiagonal d)).map E from hW]
  exact relabeled_original_image_0113 σ Y _

/-- The same relabeling simultaneously keeps (Y W), (Y D_0 W) and
(Y D_* W'). This proves the specified component of raw covariance,
without assuming that the entire H₀ equals these three images. -/
theorem relabeled_three_receiver_images_0113 (σ : Equiv.Perm ι)
    (Y : (ι → K) →ₗ[K] V) (d₀ dStar : ι → K) (W W' : Submodule K (ι → K)) :
    let E := (coordRelabel (K:=K) σ).toLinearMap
    let Y' := relabeledBasis σ Y
    (W.map E).map Y' = W.map Y ∧
    ((W.map E).map (coordinateDiagonal (d₀ ∘ σ.symm))).map Y' =
      (W.map (coordinateDiagonal d₀)).map Y ∧
    ((W'.map E).map (coordinateDiagonal (dStar ∘ σ.symm))).map Y' =
      (W'.map (coordinateDiagonal dStar)).map Y :=
  ⟨relabeled_original_image_0113 σ Y W,
   relabeled_diagonal_image_0113 σ Y d₀ W,relabeled_diagonal_image_0113 σ Y dStar W'⟩

theorem relabeled_selected_columns_0113 (σ : Equiv.Perm ι) (f : ι → V) (s : Finset ι) :
    Submodule.span K (f '' (s : Set ι)) =
      Submodule.span K ((f ∘ σ.symm) '' ((s.map σ.toEmbedding : Finset ι) : Set ι)) := by
  classical
  congr 1
  ext v
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨σ i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
    simp
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i,hi,by simp⟩

#print axioms relabeled_three_receiver_images_0113
#print axioms relabeled_selected_columns_0113
end RectangularH3.X2
