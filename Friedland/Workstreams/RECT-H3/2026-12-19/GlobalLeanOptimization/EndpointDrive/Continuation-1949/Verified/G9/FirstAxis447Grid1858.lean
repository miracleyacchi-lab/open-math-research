import FirstAxis447R01858
import FirstAxis447R321858
import FirstAxis447R641858
import FirstAxis447R961858
import FirstAxis447P01858
import FirstAxis447P321858
import FirstAxis447P641858
import FirstAxis447P961858
import FirstAxis447W01858
import FirstAxis447W321858
import FirstAxis447W641858
import FirstAxis447W961858
import FirstAxis447W1281858
import FirstAxis447I01858
import FirstAxis447I641858

namespace RectangularH3.FirstAxis4Local1858
open Packed5

theorem readAll : ∀ (i : Fin 112) (j : Fin 135), entry A i j % 5 = evalCoeffs X Y Z i j % 5 := by
  intro i j
  by_cases h0 : i.val < 8
  · exact checkedRel checkR0 (by omega) h0 j.isLt
  by_cases h8 : i.val < 16
  · exact checkedRel checkR8 (by omega) h8 j.isLt
  by_cases h16 : i.val < 24
  · exact checkedRel checkR16 (by omega) h16 j.isLt
  by_cases h24 : i.val < 32
  · exact checkedRel checkR24 (by omega) h24 j.isLt
  by_cases h32 : i.val < 40
  · exact checkedRel checkR32 (by omega) h32 j.isLt
  by_cases h40 : i.val < 48
  · exact checkedRel checkR40 (by omega) h40 j.isLt
  by_cases h48 : i.val < 56
  · exact checkedRel checkR48 (by omega) h48 j.isLt
  by_cases h56 : i.val < 64
  · exact checkedRel checkR56 (by omega) h56 j.isLt
  by_cases h64 : i.val < 72
  · exact checkedRel checkR64 (by omega) h64 j.isLt
  by_cases h72 : i.val < 80
  · exact checkedRel checkR72 (by omega) h72 j.isLt
  by_cases h80 : i.val < 88
  · exact checkedRel checkR80 (by omega) h80 j.isLt
  by_cases h88 : i.val < 96
  · exact checkedRel checkR88 (by omega) h88 j.isLt
  by_cases h96 : i.val < 104
  · exact checkedRel checkR96 (by omega) h96 j.isLt
  exact checkedRel checkR104 (by omega) i.isLt j.isLt

theorem prodAll : ∀ i : Fin 112, checkWideRow A W I Q 135 112 i = true := by
  intro i
  by_cases h0 : i.val < 8
  · exact checkedWideBlock checkP0 (by omega) h0
  by_cases h8 : i.val < 16
  · exact checkedWideBlock checkP8 (by omega) h8
  by_cases h16 : i.val < 24
  · exact checkedWideBlock checkP16 (by omega) h16
  by_cases h24 : i.val < 32
  · exact checkedWideBlock checkP24 (by omega) h24
  by_cases h32 : i.val < 40
  · exact checkedWideBlock checkP32 (by omega) h32
  by_cases h40 : i.val < 48
  · exact checkedWideBlock checkP40 (by omega) h40
  by_cases h48 : i.val < 56
  · exact checkedWideBlock checkP48 (by omega) h48
  by_cases h56 : i.val < 64
  · exact checkedWideBlock checkP56 (by omega) h56
  by_cases h64 : i.val < 72
  · exact checkedWideBlock checkP64 (by omega) h64
  by_cases h72 : i.val < 80
  · exact checkedWideBlock checkP72 (by omega) h72
  by_cases h80 : i.val < 88
  · exact checkedWideBlock checkP80 (by omega) h80
  by_cases h88 : i.val < 96
  · exact checkedWideBlock checkP88 (by omega) h88
  by_cases h96 : i.val < 104
  · exact checkedWideBlock checkP96 (by omega) h96
  exact checkedWideBlock checkP104 (by omega) i.isLt

theorem wideAll : ∀ i : Fin 135, W.at i = pack 8192 112 (entry B i) := by
  intro i
  by_cases h0 : i.val < 8
  · exact checkedWideInput checkW0 (by omega) h0
  by_cases h8 : i.val < 16
  · exact checkedWideInput checkW8 (by omega) h8
  by_cases h16 : i.val < 24
  · exact checkedWideInput checkW16 (by omega) h16
  by_cases h24 : i.val < 32
  · exact checkedWideInput checkW24 (by omega) h24
  by_cases h32 : i.val < 40
  · exact checkedWideInput checkW32 (by omega) h32
  by_cases h40 : i.val < 48
  · exact checkedWideInput checkW40 (by omega) h40
  by_cases h48 : i.val < 56
  · exact checkedWideInput checkW48 (by omega) h48
  by_cases h56 : i.val < 64
  · exact checkedWideInput checkW56 (by omega) h56
  by_cases h64 : i.val < 72
  · exact checkedWideInput checkW64 (by omega) h64
  by_cases h72 : i.val < 80
  · exact checkedWideInput checkW72 (by omega) h72
  by_cases h80 : i.val < 88
  · exact checkedWideInput checkW80 (by omega) h80
  by_cases h88 : i.val < 96
  · exact checkedWideInput checkW88 (by omega) h88
  by_cases h96 : i.val < 104
  · exact checkedWideInput checkW96 (by omega) h96
  by_cases h104 : i.val < 112
  · exact checkedWideInput checkW104 (by omega) h104
  by_cases h112 : i.val < 120
  · exact checkedWideInput checkW112 (by omega) h112
  by_cases h120 : i.val < 128
  · exact checkedWideInput checkW120 (by omega) h120
  exact checkedWideInput checkW128 (by omega) i.isLt

theorem deltaAll : ∀ i j : Fin 112, entry I i j = if i.val=j.val then 1 else 0 := by
  intro i j
  by_cases h0 : i.val < 16
  · exact checkedDelta checkI0 (by omega) h0 j.isLt
  by_cases h16 : i.val < 32
  · exact checkedDelta checkI16 (by omega) h16 j.isLt
  by_cases h32 : i.val < 48
  · exact checkedDelta checkI32 (by omega) h32 j.isLt
  by_cases h48 : i.val < 64
  · exact checkedDelta checkI48 (by omega) h48 j.isLt
  by_cases h64 : i.val < 80
  · exact checkedDelta checkI64 (by omega) h64 j.isLt
  by_cases h80 : i.val < 96
  · exact checkedDelta checkI80 (by omega) h80 j.isLt
  exact checkedDelta checkI96 (by omega) i.isLt j.isLt

theorem grid_4_4_7_1858 : GridSpan 4 4 7 9 := by
  apply grid_of_physical_product X Y Z A B readAll
  rw [mul_of_wide (W:=W) (C:=I) (T:=Q) (by decide) wideAll prodAll]
  exact matrix_delta deltaAll

#print axioms grid_4_4_7_1858
end RectangularH3.FirstAxis4Local1858
