import FirstAxis557R02333
import FirstAxis557R322333
import FirstAxis557R642333
import FirstAxis557R962333
import FirstAxis557R1282333
import FirstAxis557R1602333
import FirstAxis557W02333
import FirstAxis557W322333
import FirstAxis557W642333
import FirstAxis557W962333
import FirstAxis557W1282333
import FirstAxis557W1602333
import FirstAxis557W1922333
namespace RectangularH3.FirstAxis557
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
theorem allRows : ∀ l : Fin 175, SparseTangentPacked2033.checkRow 5 5 7 12 X Y Z W Q l = true := by
  intro i
  by_cases h0 : i.val < 8
  · exact rowAt checkR0 (by omega) h0
  by_cases h8 : i.val < 16
  · exact rowAt checkR8 (by omega) h8
  by_cases h16 : i.val < 24
  · exact rowAt checkR16 (by omega) h16
  by_cases h24 : i.val < 32
  · exact rowAt checkR24 (by omega) h24
  by_cases h32 : i.val < 40
  · exact rowAt checkR32 (by omega) h32
  by_cases h40 : i.val < 48
  · exact rowAt checkR40 (by omega) h40
  by_cases h48 : i.val < 56
  · exact rowAt checkR48 (by omega) h48
  by_cases h56 : i.val < 64
  · exact rowAt checkR56 (by omega) h56
  by_cases h64 : i.val < 72
  · exact rowAt checkR64 (by omega) h64
  by_cases h72 : i.val < 80
  · exact rowAt checkR72 (by omega) h72
  by_cases h80 : i.val < 88
  · exact rowAt checkR80 (by omega) h80
  by_cases h88 : i.val < 96
  · exact rowAt checkR88 (by omega) h88
  by_cases h96 : i.val < 104
  · exact rowAt checkR96 (by omega) h96
  by_cases h104 : i.val < 112
  · exact rowAt checkR104 (by omega) h104
  by_cases h112 : i.val < 120
  · exact rowAt checkR112 (by omega) h112
  by_cases h120 : i.val < 128
  · exact rowAt checkR120 (by omega) h120
  by_cases h128 : i.val < 136
  · exact rowAt checkR128 (by omega) h128
  by_cases h136 : i.val < 144
  · exact rowAt checkR136 (by omega) h136
  by_cases h144 : i.val < 152
  · exact rowAt checkR144 (by omega) h144
  by_cases h152 : i.val < 160
  · exact rowAt checkR152 (by omega) h152
  by_cases h160 : i.val < 168
  · exact rowAt checkR160 (by omega) h160
  exact rowAt checkR168 (by omega) i.isLt

theorem allWords : ∀ p : Fin 204, W.at p = pack 8192 175 (entry B p) := by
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
  by_cases h128 : i.val < 136
  · exact checkedWideInput checkW128 (by omega) h128
  by_cases h136 : i.val < 144
  · exact checkedWideInput checkW136 (by omega) h136
  by_cases h144 : i.val < 152
  · exact checkedWideInput checkW144 (by omega) h144
  by_cases h152 : i.val < 160
  · exact checkedWideInput checkW152 (by omega) h152
  by_cases h160 : i.val < 168
  · exact checkedWideInput checkW160 (by omega) h160
  by_cases h168 : i.val < 176
  · exact checkedWideInput checkW168 (by omega) h168
  by_cases h176 : i.val < 184
  · exact checkedWideInput checkW176 (by omega) h176
  by_cases h184 : i.val < 192
  · exact checkedWideInput checkW184 (by omega) h184
  by_cases h192 : i.val < 200
  · exact checkedWideInput checkW192 (by omega) h192
  exact checkedWideInput checkW200 (by omega) i.isLt

theorem grid_5_5_7_2333 : GridSpan 5 5 7 12 :=
  SparseTangentPacked2033.grid_of_sparse (by decide) (by decide) X Y Z B W Q allWords allRows
#print axioms grid_5_5_7_2333
end RectangularH3.FirstAxis557
