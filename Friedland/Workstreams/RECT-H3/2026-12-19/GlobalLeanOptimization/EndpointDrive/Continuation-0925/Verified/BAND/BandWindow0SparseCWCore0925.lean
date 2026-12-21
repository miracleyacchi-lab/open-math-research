import BandWindow0PhysicalSparseTailCore0916
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem win0_actual_CW_tail_0925 (off : Fin 2) (j : Fin 30) :
    win0Physical win0K (⟨10+off.val, by have := off.isLt; omega⟩ : Fin 24) j =
      ∑ k : Fin 13, win0YSmall k * win0WSmall (win0PairFreeArm off k) j := by
  rw [win0_physical_factor,Matrix.mul_apply]
  simp_rw [win0CRead,band_pureC_tail_arm,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

#print axioms win0_actual_CW_tail_0925
end RectangularH3.LowDeficit.BAND
