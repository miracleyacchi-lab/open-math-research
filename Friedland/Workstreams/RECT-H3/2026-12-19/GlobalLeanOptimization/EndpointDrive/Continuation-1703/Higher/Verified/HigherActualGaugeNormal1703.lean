import HigherRetainedNormalRawReadback1139

namespace RectangularH3.LowDeficit
open Matrix LinearMap Module

/-- Gauge precisely the horizontal owner coordinates and keep the literal
vertical and shared coordinates of the same retained array. -/
noncomputable def higherActualGaugeRecord1703
    {H I J : Type*} [Fintype J] [DecidableEq J] {E : ℕ}
    (R : HigherRetainedRecordCells H I J → Fin E → ℂ)
    (g : H → (J → ℂ) ≃ₗ[ℂ] (J → ℂ)) :
    HigherRetainedRecordCells H I J → Fin E → ℂ :=
  fun q e => match q with
  | .inl (i,j) => ∑ t, R (.inl (i,t)) e * g i (Pi.single j 1) t
  | .inr c => R (.inr c) e

/-- This is the exact hN input of the original raw-reference consumer:
the gauge applied when pulling back Q leaves the actual normal kernel,
not just its dimension, unchanged. -/
theorem higher_actual_gauge_normal1703
    {H I J : Type*} [Fintype J] [DecidableEq J] {E : ℕ}
    (R : HigherRetainedRecordCells H I J → Fin E → ℂ)
    (g : H → (J → ℂ) ≃ₗ[ℂ] (J → ℂ)) (i : H) :
    LinearMap.ker (higherRetainedRows (higherActualGaugeRecord1703 R g) i).mulVecLin =
      LinearMap.ker (higherRetainedRows R i).mulVecLin := by
  classical
  let M : Matrix (Fin E) J ℂ := of fun e j => R (.inl (i,j)) e
  ext z
  simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  let f : (J → ℂ) →ₗ[ℂ] ℂ :=
    (∑ e, z e • (LinearMap.proj e : (Fin E → ℂ) →ₗ[ℂ] ℂ)).comp M.mulVecLin
  have hf (u : J → ℂ) : f u = ∑ e, (∑ t, R (.inl (i,t)) e * u t) * z e := by
    simp only [f, M, LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,LinearMap.proj_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro e _
    exact mul_comm _ _
  have hOld (j : J) :
      (higherRetainedRows R i).mulVec z (.inl (.inl j)) = f (Pi.single j 1) := by
    rw [hf]
    change (∑ e, R (.inl (i,j)) e * z e) = _
    simp [Pi.single_apply,mul_ite]
  have hNew (j : J) :
      (higherRetainedRows (higherActualGaugeRecord1703 R g) i).mulVec z (.inl (.inl j)) =
        f (g i (Pi.single j 1)) := by
    rw [hf]
    rfl
  have hf0 (h : ∀ j, f (Pi.single j 1) = 0) : f = 0 := by
    apply (Pi.basisFun ℂ J).ext
    intro j
    simpa only [Pi.basisFun_apply, LinearMap.zero_apply] using h j
  constructor
  · intro hn
    have hfg : f.comp (g i).toLinearMap = 0 := by
      apply (Pi.basisFun ℂ J).ext
      intro j
      rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply, ← hNew]
      exact congrFun hn (.inl (.inl j))
    have hzero (v : J → ℂ) : f v = 0 := by
      obtain ⟨u,rfl⟩ := (g i).surjective v
      exact congrFun (congrArg DFunLike.coe hfg) u
    funext q
    rcases q with (j | s)
    · rcases j with (j|j)
      · rw [hOld]
        exact hzero _
      · exact congrFun hn (.inl (.inr j))
    · exact congrFun hn (.inr s)
  · intro ho
    have hzero : f = 0 := hf0 (fun j => by
      rw [← hOld]
      exact congrFun ho (.inl (.inl j)))
    funext q
    rcases q with (j|s)
    · rcases j with (j|j)
      · rw [hNew,hzero,LinearMap.zero_apply]
        rfl
      · exact congrFun ho (.inl (.inr j))
    · exact congrFun ho (.inr s)

#print axioms higher_actual_gauge_normal1703
end RectangularH3.LowDeficit
