import BandWindow0PhysicalReadback
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix

private def nineTail (k : Fin 8) : Fin 34 := ⟨k.val, by omega⟩
private def nineY (k : Fin 8) : Fin 13 := ⟨5+k.val, by omega⟩
private def nineLead (k : Fin 5) : Fin 13 := ⟨k.val, by omega⟩

private theorem nineTail_readback (k : Fin 8) :
    pairPilotFree (nineTail k) = ((10 : Fin 13), nineY k) := by
  fin_cases k <;> rfl

/-- Isolate exactly five pivot terms of the physical mixed row; the other
eight actual basis rows are the already certified identity tail. -/
theorem win0_C9_sparse1226 (f : Fin 34) :
    win0CRead 9 f =
      (∑ k : Fin 5, win0YSmall (nineLead k) * pairPilotN (10,nineLead k) f) +
      (∑ k : Fin 8, if nineTail k = f then win0YSmall (nineY k) else 0) := by
  have hf (k : Fin 8) :
      pairPilotN (10,nineY k) f = if nineTail k=f then 1 else 0 := by
    have hh := congrArg (fun M : Matrix (Fin 34) (Fin 34) (ZMod 1009) =>
      M (nineTail k) f) pairPilotN_free
    simpa only [Matrix.submatrix_apply,id_eq,Matrix.one_apply,nineTail_readback] using hh
  have harm : win0ArmIndex (9 : Fin 24) =
      Sum.inl ⟨(10 : Fin 13),by decide⟩ := rfl
  unfold win0CRead win0CSmallForm
  rw [harm]
  change (∑ j : Fin 13, win0YSmall j * pairPilotN (10,j) f) = _
  let e : Fin 5 ⊕ Fin 8 ≃ Fin 13 := finSumFinEquiv
  rw [← e.sum_comp, Fintype.sum_sum_type]
  change (∑ k : Fin 5, _) + (∑ k : Fin 8,
    win0YSmall (nineY k) * pairPilotN (10,nineY k) f) = _
  simp only [hf,mul_ite,mul_one,mul_zero]
  congr 1
#print axioms win0_C9_sparse1226
end RectangularH3.LowDeficit.BAND
