import SixOneDisjointCycles134
import SixOneCycleNull134
import SixOneMatrixReindex135

/-! Exact root image test for the actual reindexed collection of cycles.
One singular cycle contributes one condition; every other cycle is onto. -/
namespace RectangularH3.FirstAxes.SixOne

open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section

variable {F : Type*} [Field F]
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem cycleBlock_apply (B : J → Matrix I I F) (x : I × J → F) (i : I) (j : J) :
    (Matrix.blockDiagonal B).mulVec x (i,j) = (B j).mulVec (fun k => x (k,j)) i := by
  classical
  simp [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]

omit [Fintype K] [DecidableEq K] [DecidableEq I] in
theorem cycleBlocks_one_root (B : J → Matrix I I F) (j₀ : J) (z₀ : I → F)
    (hbad : ∀ y : I → F, (∑ i,z₀ i*y i)=0 ↔ ∃ x,(B j₀).mulVec x=y)
    (hgood : ∀ j, j≠j₀ → Function.Surjective (B j).mulVec) :
    ∃ z : I × J → F, ∀ y : I × J → F, (∑ k,z k*y k)=0 ↔
      ∃ x,(Matrix.blockDiagonal B).mulVec x=y := by
  classical
  let z : I × J → F := fun ij => if ij.2=j₀ then z₀ ij.1 else 0
  refine ⟨z,fun y => ?_⟩
  have he : (∑ ij,z ij*y ij) = ∑ i,z₀ i*y (i,j₀) := by
    simp [z,Fintype.sum_prod_type,ite_mul]
  rw [he,hbad]
  constructor
  · rintro ⟨x₀,h₀⟩
    have h (j : J) : ∃ x, (B j).mulVec x = (fun i => y (i,j)) := by
      by_cases hj : j=j₀
      · subst j
        exact ⟨x₀,h₀⟩
      · exact hgood j hj _
    choose x hx using h
    refine ⟨fun ij => x ij.2 ij.1,?_⟩
    funext ij
    obtain ⟨i,j⟩ := ij
    rw [cycleBlock_apply]
    exact congrFun (hx j) i
  · rintro ⟨x,hx⟩
    refine ⟨fun i => x (i,j₀),?_⟩
    funext i
    rw [← cycleBlock_apply B x i j₀]
    exact congrFun hx (i,j₀)

omit [DecidableEq I] [DecidableEq J] [Fintype J] [DecidableEq K] in
theorem root_row_reindex (E : I ≃ K) (A : Matrix K K F) (B : Matrix I I F)
    (hE : A.submatrix E E=B) (w : I → F)
    (hw : ∀ y : I → F, (∑ i,w i*y i)=0 ↔ ∃ x,B.mulVec x=y) :
    ∃ z : K → F, ∀ y : K → F, (∑ i,z i*y i)=0 ↔ ∃ x,A.mulVec x=y := by
  classical
  refine ⟨fun i => w (E.symm i),fun y => ?_⟩
  have he : (∑ i : K,w (E.symm i)*y i) = ∑ p : I,w p*(y ∘ E) p := by
    rw [← E.sum_comp]
    simp [Function.comp_apply]
  rw [he,hw]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x ∘ E.symm,?_⟩
    funext i
    obtain ⟨j,rfl⟩ := E.surjective i
    have h := congrFun (Matrix.submatrix_mulVec_equiv A x E E) j
    rw [hE,hx] at h
    exact h.symm
  · rintro ⟨x,hx⟩
    refine ⟨x ∘ E,?_⟩
    have h := Matrix.submatrix_mulVec_equiv A (x ∘ E) E E
    have hh : (x ∘ E) ∘ E.symm=x := by funext i; simp [Function.comp_apply]
    rwa [hE,hh,hx] at h

omit [Fintype K] [DecidableEq K] [Fintype I] [Fintype J] in
theorem eval_disjoint_cycles (x : F)
    (σ : J → Equiv.Perm I) (u : J → I → F) (e : J → I → ℕ) :
    evalMatrix x
      (binH (Equiv.prodCongrLeft σ) (fun ij => u ij.2 ij.1) (fun ij => e ij.2 ij.1)) =
        Matrix.blockDiagonal (fun j => evalMatrix x (binH (σ j) (u j) (e j))) := by
  rw [binH_disjoint_cycles]
  exact Matrix.blockDiagonal_map _ _ (map_zero (Polynomial.evalRingHom x))

omit [DecidableEq K] in
theorem reindexed_actual_root_image (x : F) (E : I × J ≃ K)
    (σ : J → Equiv.Perm I) (τ : Equiv.Perm K)
    (hE : ∀ ij, E (Equiv.prodCongrLeft σ ij)=τ (E ij))
    (u : K → F) (e : K → ℕ) (j₀ : J) (w : I → F) [DecidableEq K]
    (hbad : ∀ y : I → F, (∑ i,w i*y i)=0 ↔ ∃ x',
      (evalMatrix x (binH (σ j₀) (fun i => u (E (i,j₀))) (fun i => e (E (i,j₀))))).mulVec x'=y)
    (hgood : ∀ j, j≠j₀ →
      (evalMatrix x (binH (σ j) (fun i => u (E (i,j))) (fun i => e (E (i,j))))).det≠0) :
    ∃ z : K → F, ∀ y : K → F, (∑ i,z i*y i)=0 ↔
      ∃ x', (evalMatrix x (binH τ u e)).mulVec x'=y := by
  let B (j : J) := evalMatrix x (binH (σ j) (fun i => u (E (i,j))) (fun i => e (E (i,j))))
  have hs (j : J) (hj : j≠j₀) : Function.Surjective (B j).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hgood j hj)))
  obtain ⟨w', hw'⟩ := cycleBlocks_one_root B j₀ w hbad hs
  apply root_row_reindex E (evalMatrix x (binH τ u e)) (Matrix.blockDiagonal B) ?_ w' hw'
  change evalMatrix x ((binH τ u e).submatrix E E)=_
  rw [binH_submatrix_conjugate E _ τ hE u e]
  exact eval_disjoint_cycles x σ (fun j i => u (E (i,j))) (fun j i => e (E (i,j)))

#print axioms reindexed_actual_root_image
end
end RectangularH3.FirstAxes.SixOne

