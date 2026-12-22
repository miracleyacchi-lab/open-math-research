import X2CotypeIntersectionNumerator1352
import Mathlib.Data.Matrix.ColumnRowPartitioned
import X2NearPivot0922

namespace RectangularH3.X2
open Matrix MvPolynomial Module
open scoped Matrix

variable {K N I J : Type*} [Field K]
  [Fintype N] [DecidableEq N] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem cotype_pick_full_rows1352 {L : Type*} [Fintype L] (D : Matrix N L K)
    (h : Function.Surjective D.mulVec) :
    ∃ p : N ↪ L, (D.submatrix id p).det ≠ 0 := by
  classical
  have hR : D.rank = finrank K (N → K) := by
    change finrank K (LinearMap.range D.mulVecLin) = _
    rw [LinearMap.range_eq_top.mpr h,finrank_top]
  have hdR : D.transpose.rank = finrank K (N → K) := by
    rwa [Matrix.rank_transpose]
  have hk := LinearMap.finrank_range_add_finrank_ker D.transpose.mulVecLin
  change finrank K (LinearMap.range D.transpose.mulVecLin) = _ at hdR
  have hk₀ : finrank K (LinearMap.ker D.transpose.mulVecLin) = 0 := by omega
  have hi : Function.Injective D.transpose.mulVec := LinearMap.ker_eq_bot.mp
    (Submodule.finrank_eq_zero.mp hk₀)
  let P : Matrix N L (MvPolynomial (Fin 3) K) := D.map C
  have hP : P.map (eval 0) = D := by ext i j; exact eval_C _
  obtain ⟨pick,hpick⟩ := near_minor_pivot_of_kernel0922 P (by rwa [hP])
  have he := (eval (0 : Fin 3 → K)).map_det (P.submatrix id pick)
  rw [he] at hpick
  have hsub : (P.submatrix id pick).map (eval 0) = D.submatrix id pick := by
    ext i j
    exact congrFun (congrFun hP i) (pick j)
  exact ⟨pick,by simpa only [RingHom.mapMatrix_apply,hsub] using hpick⟩

/-- At every admissible cotype point the universal polynomial target
bank reads as the entire fixed actual pair intersection, without
forcing this pair's nonzero pivot on another local witness. -/
theorem cotype_physical_target_point1419 {σ : Type*}
    (A : Matrix N I (MvPolynomial σ K)) (B : Matrix N J (MvPolynomial σ K))
    (x : σ → K)
    (h : LinearMap.range (A.map (eval x)).mulVecLin ⊔
      LinearMap.range (B.map (eval x)).mulVecLin = ⊤) :
    LinearMap.range ((cotypeUniversalIntersection1352 A B).map (eval x)).mulVecLin =
      LinearMap.range (A.map (eval x)).mulVecLin ⊓ LinearMap.range (B.map (eval x)).mulVecLin := by
  rw [cotype_universal_intersection_eval1352]
  let A₀ := A.map (eval x)
  let B₀ := B.map (eval x)
  have h₀ : Function.Surjective (fromCols A₀ B₀).mulVec := by
    intro y
    have hy : y ∈ LinearMap.range A₀.mulVecLin ⊔ LinearMap.range B₀.mulVecLin := by
      rw [h]
      exact Submodule.mem_top
    obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := Submodule.mem_sup.mp hy
    exact ⟨Sum.elim a b,by rw [fromCols_mulVec_sumElim]; exact he⟩
  have h₁ : Function.Surjective (fromCols A₀ (-B₀)).mulVec := by
    intro y
    obtain ⟨v,hv⟩ := h₀ y
    refine ⟨Sum.elim (v ∘ Sum.inl) (-(v ∘ Sum.inr)),?_⟩
    rw [fromCols_mulVec_sumElim,Matrix.neg_mulVec_neg,← fromCols_mulVec]
    exact hv
  obtain ⟨p,hp⟩ := cotype_pick_full_rows1352 _ h₁
  exact cotype_universal_intersection_exact1352 A₀ B₀ p hp

#print axioms cotype_physical_target_point1419
end RectangularH3.X2
