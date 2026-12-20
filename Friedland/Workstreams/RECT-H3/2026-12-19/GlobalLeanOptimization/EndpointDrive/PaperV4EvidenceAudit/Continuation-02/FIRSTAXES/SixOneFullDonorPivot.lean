import SixOnePivotChart140
namespace RectangularH3.FirstAxes.SixOne
open Matrix
variable {F J : Type*} [Field F] {n k l : ℕ}

theorem pivotChart_full_lift
    (U : J → Fin (k+1) → F) (V : J → Fin (l+1) → F)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (hU : U i 0 ≠ 0) (hV : V i 0 ≠ 0)
    (hp : Function.Surjective (pivotChart U V i labels E).mulVec)
    (u : Fin (k+1) → F) (v : Fin (l+1) → F) :
    ∃ (w : Fin (n+1) → F) (α β : F),
      linearTarget U labels w + α • U i = u ∧ linearTarget V labels w + β • V i = v := by
  obtain ⟨w,hw⟩ := hp (fun r => (E r).elim (linePivot (U i) u) (linePivot (V i) v))
  have hrow (r : Fin n) :
      (pivotChart U V i labels E).mulVec w r =
        (E r).elim (linePivot (U i) (linearTarget U labels w))
          (linePivot (V i) (linearTarget V labels w)) := by
    simp only [Matrix.mulVec,dotProduct,pivotChart,Matrix.of_apply]
    cases hh : E r with
    | inl a => exact (linePivot_linearTarget U i labels w a).symm
    | inr b => exact (linePivot_linearTarget V i labels w b).symm
  have hu (a : Fin k) : linePivot (U i) (linearTarget U labels w) a = linePivot (U i) u a := by
    simpa only [Equiv.apply_symm_apply,Sum.elim_inl] using
      (hrow (E.symm (Sum.inl a))).symm.trans (congrFun hw _)
  have hv (b : Fin l) : linePivot (V i) (linearTarget V labels w) b = linePivot (V i) v b := by
    simpa only [Equiv.apply_symm_apply,Sum.elim_inr] using
      (hrow (E.symm (Sum.inr b))).symm.trans (congrFun hw _)
  obtain ⟨α,hα⟩ := (linePivot_zero_iff (U i) (u - linearTarget U labels w) hU).mp (fun a => by
    have h := hu a
    simp only [linePivot, Pi.sub_apply] at h ⊢
    rw [mul_sub, mul_sub, sub_sub_sub_comm, ← h, sub_self])
  obtain ⟨β,hβ⟩ := (linePivot_zero_iff (V i) (v - linearTarget V labels w) hV).mp (fun b => by
    have h := hv b
    simp only [linePivot, Pi.sub_apply] at h ⊢
    rw [mul_sub, mul_sub, sub_sub_sub_comm, ← h, sub_self])
  refine ⟨w,α,β,?_,?_⟩
  · rw [← hα]
    exact (add_comm _ _).trans (sub_add_cancel _ _)
  · rw [← hβ]
    exact (add_comm _ _).trans (sub_add_cancel _ _)
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.pivotChart_full_lift
