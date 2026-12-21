import SharedSpineFixedPActualShiftReference
import SharedSpineFixedPCoordinateReadbackRelink1159

namespace RectangularH3.SharedSpine
open Module LinearMap Matrix
variable {K V D I : Type} [Field K] [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

/-- Put the proved rectangular shift center into the actual preselected
core coordinates. Its projection is the very same P from the first row. -/
theorem fixedP_actual_shift_matrix_reference
    {t : ℕ} (n : D → ℕ) (lam : Fin t → K)
    (hlam : Function.Injective lam) (hlen : ∀ g, t ≤ n g+1)
    (e : (V → K) ≃ₗ[K] BatchCoreInput K n)
    (P : Matrix D V K) (hP : Function.Surjective P.mulVec) :
    ∃ A : Matrix V V K,
      (∀ i, Function.Injective (fixedPBatchPencil P (lam i) A).mulVec) ∧
      Function.Injective (fixedPDirectnessMatrix P lam A).mulVec := by
  classical
  let P₁ := P.toLin'.comp e.symm.toLinearMap
  have hP₁ : Function.Surjective P₁ := by
    change Function.Surjective (fun v => P.toLin' (e.symm v))
    exact (show Function.Surjective P.toLin' from hP).comp e.symm.surjective
  obtain ⟨A₀,hR,hD⟩ := fixedP_actual_shift_reference n lam hlam hlen P₁ hP₁
  let A₁ := e.symm.toLinearMap.comp (A₀.comp e.toLinearMap)
  have hEp (v : V → K) : P₁ (e v) = P.toLin' v := by simp [P₁]
  have hEa (v : V → K) : e (A₁ v) = A₀ (e v) := by simp [A₁]
  obtain ⟨hr,hd⟩ := fixedP_reference_coordinate_readback P.toLin' A₁ lam (by
    intro i x y h
    apply e.injective
    apply hR i
    have hx := congrArg (fun p : (V → K) × (D → K) => (e p.1,p.2)) h
    simpa [map_sub,map_smul,hEa,hEp] using hx) (by
    intro z θ hEq hSum
    let z' (i : Fin t) := (z i).comp e.symm.toLinearMap
    have heq (i : Fin t) (v : BatchCoreInput K n) :
      z' i (A₀ v-lam i • v)+θ i (P₁ v)=0 := by
      obtain ⟨w,rfl⟩ := e.surjective v
      rw [← hEa, ← map_smul, ← map_sub, hEp]
      simpa [z'] using hEq i w
    have hsum : ∑ i, z' i = 0 := by
      apply LinearMap.ext
      intro v
      simpa only [z', LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        LinearEquiv.coe_toLinearMap]
        using LinearMap.congr_fun hSum (e.symm v)
    obtain ⟨hz,hθ⟩ := hD z' θ heq hsum
    refine ⟨funext (fun i => LinearMap.ext (fun v => ?_)),hθ⟩
    have hh := LinearMap.congr_fun (congrFun hz i) (e v)
    simpa [z'] using hh)
  exact ⟨A₁.toMatrix', by simpa only [LinearMap.toMatrix'_toLin'] using hr,
    by simpa only [LinearMap.toMatrix'_toLin'] using hd⟩

#print axioms fixedP_actual_shift_matrix_reference
end RectangularH3.SharedSpine
