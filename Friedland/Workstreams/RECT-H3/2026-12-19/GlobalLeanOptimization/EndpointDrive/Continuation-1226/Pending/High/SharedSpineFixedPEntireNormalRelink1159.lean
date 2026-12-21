import SharedSpineFixedPActualPencil
import SharedSpineFixedPCoordinateReadbackRelink1159
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.SharedSpine
open Matrix LinearMap Module
variable {K V D I : Type} [Field K] [Fintype V] [DecidableEq V]
    [Fintype D] [Fintype I] [DecidableEq I]

noncomputable def fixedPCovectorOfRow {J : Type*} [Fintype J] (v : J → K) :
    Dual K (J → K) :=
  Fintype.linearCombination K v

theorem fixedPCovectorOfRow_apply {J : Type*} [Fintype J] (x w : J → K) :
    fixedPCovectorOfRow x w = x ⬝ᵥ w := by
  simp [fixedPCovectorOfRow, Fintype.linearCombination_apply, dotProduct, mul_comm]

/-- The exact affine H rows at the common Q-point are the full physical
pencil annihilators; the nonzero pivot is the actual selected pivot of Z. -/
theorem fixedP_same_chart_entire_normal {d : ℕ}
    (hd : Fintype.card D = d)
    (Z : Matrix (I × Fin d) V K) (Θ : Matrix (I × Fin d) D K)
    (E : Matrix V (I × Fin d) K) (hZ : (Z*E).det ≠ 0)
    (P : Matrix D V K) (A : Matrix V V K) (lam : I → K)
    (heq : Z*A + Θ*P = Matrix.diagonal (fun u : I × Fin d => lam u.1) * Z)
    (hr : ∀ i, Function.Injective (fixedPBatchPencil P (lam i) A).mulVec)
    (i : I) :
    Submodule.span K (Set.range (fun l : Fin d =>
      (fixedPCovectorOfRow (Z.row (i,l))).coprod (fixedPCovectorOfRow (Θ.row (i,l))))) =
      (LinearMap.range ((A.toLin' - lam i • LinearMap.id).prod P.toLin')).dualAnnihilator := by
  classical
  have hZT : Function.Injective Zᵀ.mulVec := by
    intro x y h
    have hu : IsUnit ((Z*E)ᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose]))
    apply Matrix.mulVec_injective_of_isUnit hu
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  have hrows : LinearIndependent K (fun u : I × Fin d => fixedPCovectorOfRow (Z.row u)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc u
    have hz : Zᵀ *ᵥ c = 0 := by
      funext j
      have h := LinearMap.congr_fun hc (Pi.single j 1)
      have h' : ∑ u, c u * Z u j = 0 := by
        simpa only [fixedPCovectorOfRow,Fintype.linearCombination_apply_single,
          LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,one_mul,
          LinearMap.zero_apply,Matrix.row] using h
      change ∑ u, Z u j * c u = 0
      simpa only [mul_comm (c _) (Z _ _)] using h'
    have h : c = 0 := hZT (hz.trans (Matrix.mulVec_zero _).symm)
    exact congrFun h u
  refine fixedP_prescribed_entire_pencil (K := K) (V := V → K) (D := D → K)
    (I := Fin d) A.toLin' P.toLin' (lam i)
    (fun l => fixedPCovectorOfRow (Z.row (i,l))) (fun l => fixedPCovectorOfRow (Θ.row (i,l)))
    (by rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, hd])
    (hrows.comp (fun l => (i,l)) (fun _ _ h => congrArg Prod.snd h)) ?_ ?_
  · intro l v
    have hh := congrFun (congrArg (fun M : Matrix (I × Fin d) V K => M *ᵥ v) heq) (i,l)
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hh
    have hD : (Matrix.diagonal (fun u : I × Fin d => lam u.1) *ᵥ (Z *ᵥ v)) (i,l) =
        lam i * (Z *ᵥ v) (i,l) := by simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [hD] at hh
    simp only [fixedPCovectorOfRow_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact hh
  · intro v w h
    apply hr i
    rw [fixedPBatchPencil_mulVec_components,fixedPBatchPencil_mulVec_components]
    exact congrArg (fun p : (V → K) × (D → K) => Sum.elim p.1 p.2) h

#print axioms fixedP_same_chart_entire_normal
end RectangularH3.SharedSpine
