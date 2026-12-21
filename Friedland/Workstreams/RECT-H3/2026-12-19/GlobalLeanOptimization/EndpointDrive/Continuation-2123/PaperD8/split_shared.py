from pathlib import Path
p=Path('D8LinkedShared2123.lean')
s=p.read_text()
g=s[:s.index('theorem linked_shared_actual2123')].replace('import D8LinkedCoreRow02018','import Linked15SharedRow0_1920').replace(' LField1920', ' (ZMod 1009)')
g+='''theorem linked_shared_rows2123 (i k : Fin 8) :
    (∑ v : Fin 57, (∑ j : Fin 9, (linkedL2123 i j) *
      (linkedQNat1920 j v : ZMod 1009)) * sharedH 0 v k) = sharedMat2123 i k := by
  refine Fin.cases ?_ (fun r => ?_) i
  · have hL (j : Fin 9) : natEntry2123 ltab2123 1009 (0 : Fin 8) j = linkedL0Nat1920 j := by
      fin_cases j <;> decide +kernel
    have hS (j : Fin 8) : natEntry2123 stab2123 1009 (0 : Fin 8) j = linkedS0Nat1920 j := by
      fin_cases j <;> decide +kernel
    simpa only [linkedL2123, sharedMat2123, hL, hS] using linked_shared_row0_actual1920 k
  · simpa only [linkedL2123,sharedMat2123,sharedH,ell_Q_rest] using shared_rest r k

theorem linked_shared_left_inverse2123 : sharedInv2123 * sharedMat2123 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms linked_shared_left_inverse2123
#print axioms linked_shared_rows2123
end RectangularH3.D8Arm1552
'''
Path('D8LinkedSharedRows2123.lean').write_text(g)
p.write_text('''import D8LinkedCoreRow02018
import D8LinkedSharedRows2123

namespace RectangularH3.D8Arm1552
open Matrix
open scoped BigOperators

theorem linked_shared_actual2123 :
    linkedL2123 * (linkedQ2018 * sharedH 0) = sharedMat2123 := by
  rw [← Matrix.mul_assoc]
  ext i k
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  exact linked_shared_rows2123 i k

theorem linked_shared_injective2123 :
    Function.Injective (linkedL2123 * (linkedQ2018 * sharedH 0)).mulVec := by
  rw [linked_shared_actual2123]
  intro x y h
  have h' := congrArg sharedInv2123.mulVec h
  simpa only [Matrix.mulVec_mulVec, linked_shared_left_inverse2123, Matrix.one_mulVec] using h'

#print axioms linked_shared_actual2123
#print axioms linked_shared_injective2123
end RectangularH3.D8Arm1552
''')
