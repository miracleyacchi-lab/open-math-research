import BandWindow0PhysicalData
namespace RectangularH3.LowDeficit.BAND
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

private theorem win0_K2_tail_0_1031 (j : Fin 10) :
    win0K 2 (Fin.natAdd 24 (0:Fin 10)) j =
      if (0:Fin 10) = j then 1 else 0 := by
  fin_cases j <;> rfl

private theorem win0_K2_tail_1_1031 (j : Fin 10) :
    win0K 2 (Fin.natAdd 24 (1:Fin 10)) j =
      if (1:Fin 10) = j then 1 else 0 := by
  fin_cases j <;> rfl

private theorem win0_K2_tail_2_1031 (j : Fin 10) :
    win0K 2 (Fin.natAdd 24 (2:Fin 10)) j =
      if (2:Fin 10) = j then 1 else 0 := by
  fin_cases j <;> rfl

private theorem win0_K2_tail_3_1031 (j : Fin 10) :
    win0K 2 (Fin.natAdd 24 (3:Fin 10)) j =
      if (3:Fin 10) = j then 1 else 0 := by
  fin_cases j <;> rfl

private theorem win0_K2_tail_4_1031 (j : Fin 10) :
    win0K 2 (Fin.natAdd 24 (4:Fin 10)) j =
      if (4:Fin 10) = j then 1 else 0 := by
  fin_cases j <;> rfl

private theorem win0_K2_tail_5_1031 (j : Fin 10) :
    win0K 2 (Fin.natAdd 24 (5:Fin 10)) j =
      if (5:Fin 10) = j then 1 else 0 := by
  fin_cases j <;> rfl

private theorem win0_K2_tail_6_1031 (j : Fin 10) :
    win0K 2 (Fin.natAdd 24 (6:Fin 10)) j =
      if (6:Fin 10) = j then 1 else 0 := by
  fin_cases j <;> rfl

private theorem win0_K2_tail_7_1031 (j : Fin 10) :
    win0K 2 (Fin.natAdd 24 (7:Fin 10)) j =
      if (7:Fin 10) = j then 1 else 0 := by
  fin_cases j <;> rfl

private theorem win0_K2_tail_8_1031 (j : Fin 10) :
    win0K 2 (Fin.natAdd 24 (8:Fin 10)) j =
      if (8:Fin 10) = j then 1 else 0 := by
  fin_cases j <;> rfl

private theorem win0_K2_tail_9_1031 (j : Fin 10) :
    win0K 2 (Fin.natAdd 24 (9:Fin 10)) j =
      if (9:Fin 10) = j then 1 else 0 := by
  fin_cases j <;> rfl

theorem win0_K2_tail_1031 (i j : Fin 10) :
    win0K 2 (Fin.natAdd 24 i) j = if i=j then 1 else 0 := by
  fin_cases i
  · exact win0_K2_tail_0_1031 j
  · exact win0_K2_tail_1_1031 j
  · exact win0_K2_tail_2_1031 j
  · exact win0_K2_tail_3_1031 j
  · exact win0_K2_tail_4_1031 j
  · exact win0_K2_tail_5_1031 j
  · exact win0_K2_tail_6_1031 j
  · exact win0_K2_tail_7_1031 j
  · exact win0_K2_tail_8_1031 j
  · exact win0_K2_tail_9_1031 j

#print axioms win0_K2_tail_1031
end RectangularH3.LowDeficit.BAND
