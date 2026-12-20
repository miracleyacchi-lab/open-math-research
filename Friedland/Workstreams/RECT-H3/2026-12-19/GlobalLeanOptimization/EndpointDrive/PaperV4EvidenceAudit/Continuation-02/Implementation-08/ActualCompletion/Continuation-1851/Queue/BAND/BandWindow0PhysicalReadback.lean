import BandWindow0PhysicalData
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem win0_X_literals (i : Fin 13) :
    pilot1395.coordX (95:Fin 135) i=win0XSmall i := by
  fin_cases i <;> decide +kernel

theorem win0_Y_literals (i : Fin 13) :
    pilot1395.coordY (95:Fin 135) i=win0YSmall i := by
  fin_cases i <;> decide +kernel

/-- Each C-entry has exactly 13 nonzero candidate positions, not 169:
retain the designated first or second arm of the same row product. -/
def win0CRead : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun r f =>
  if h : r.val<12 then
    ∑ j : Fin 13, win0YSmall j * pairPilotN (⟨r.val+1,by omega⟩,j) f
  else
    ∑ i : Fin 13, win0XSmall i *
      pairPilotN (i,⟨r.val-11,by have := r.isLt; omega⟩) f

theorem win0_C_physical :
    (retainedArmRows (pilot1395.coordX (95:Fin 135)) (pilot1395.coordY (95:Fin 135)) *
      pairPilotN).submatrix win0ArmIndex id = win0CRead := by
  apply Matrix.ext
  intro r f
  change (retainedArmRows _ _).mulVec (fun p => pairPilotN p f) (win0ArmIndex r) = win0CRead r f
  by_cases hr : r.val<12
  · simp only [win0ArmIndex,dif_pos hr,retainedArmRows_left,win0_Y_literals,win0CRead]
  · simp only [win0ArmIndex,dif_neg hr,retainedArmRows_right,win0_X_literals,win0CRead]

theorem win0_W_physical : win0WeightBlock win0K = win0WSmall := by
  apply Matrix.ext
  intro i j
  obtain ⟨_,_,h0,h1,h2,_,_⟩ := pilot1395_geometry_input
  have hj := j.isLt
  have hd : j.val/10≤2 := by omega
  have hs : j.val/10=0 ∨ j.val/10=1 ∨ j.val/10=2 := by omega
  rcases hs with h | h | h
  · simp [win0WeightBlock,win0WSmall,h,h0]
  · simp [win0WeightBlock,win0WSmall,h,h1]
  · simp [win0WeightBlock,win0WSmall,h,h2]

theorem win0_physical_factor :
    win0Physical win0K = win0CRead * win0WSmall := by
  rw [←win0_C_physical,←win0_W_physical]
  apply Matrix.ext
  intro i j
  rfl

#print axioms win0_physical_factor
end RectangularH3.LowDeficit.BAND
