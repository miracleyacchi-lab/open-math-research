import FirstAxis469R02033
import FirstAxis469R362033
import FirstAxis469R722033
import FirstAxis469R1082033
import FirstAxis469R1442033
import FirstAxis469R1802033
import FirstAxis469W02033
import FirstAxis469W322033
import FirstAxis469W642033
import FirstAxis469W962033
import FirstAxis469W1282033
import FirstAxis469W1602033
import FirstAxis469W1922033
import FirstAxis469W2242033

namespace RectangularH3.FirstAxis469
open Packed5

theorem allRows : ∀ l : Fin 216, checkRow X Y Z W Q l = true := by
  intro i
  by_cases h0 : i.val < 9
  · exact rowAt checkR0 (by omega) h0
  by_cases h9 : i.val < 18
  · exact rowAt checkR9 (by omega) h9
  by_cases h18 : i.val < 27
  · exact rowAt checkR18 (by omega) h18
  by_cases h27 : i.val < 36
  · exact rowAt checkR27 (by omega) h27
  by_cases h36 : i.val < 45
  · exact rowAt checkR36 (by omega) h36
  by_cases h45 : i.val < 54
  · exact rowAt checkR45 (by omega) h45
  by_cases h54 : i.val < 63
  · exact rowAt checkR54 (by omega) h54
  by_cases h63 : i.val < 72
  · exact rowAt checkR63 (by omega) h63
  by_cases h72 : i.val < 81
  · exact rowAt checkR72 (by omega) h72
  by_cases h81 : i.val < 90
  · exact rowAt checkR81 (by omega) h81
  by_cases h90 : i.val < 99
  · exact rowAt checkR90 (by omega) h90
  by_cases h99 : i.val < 108
  · exact rowAt checkR99 (by omega) h99
  by_cases h108 : i.val < 117
  · exact rowAt checkR108 (by omega) h108
  by_cases h117 : i.val < 126
  · exact rowAt checkR117 (by omega) h117
  by_cases h126 : i.val < 135
  · exact rowAt checkR126 (by omega) h126
  by_cases h135 : i.val < 144
  · exact rowAt checkR135 (by omega) h135
  by_cases h144 : i.val < 153
  · exact rowAt checkR144 (by omega) h144
  by_cases h153 : i.val < 162
  · exact rowAt checkR153 (by omega) h153
  by_cases h162 : i.val < 171
  · exact rowAt checkR162 (by omega) h162
  by_cases h171 : i.val < 180
  · exact rowAt checkR171 (by omega) h171
  by_cases h180 : i.val < 189
  · exact rowAt checkR180 (by omega) h180
  by_cases h189 : i.val < 198
  · exact rowAt checkR189 (by omega) h189
  by_cases h198 : i.val < 207
  · exact rowAt checkR198 (by omega) h198
  exact rowAt checkR207 (by omega) i.isLt

theorem allWords : ∀ p : Fin 247, W.at p = pack 8192 216 (entry B p) := by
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
  by_cases h200 : i.val < 208
  · exact checkedWideInput checkW200 (by omega) h200
  by_cases h208 : i.val < 216
  · exact checkedWideInput checkW208 (by omega) h208
  by_cases h216 : i.val < 224
  · exact checkedWideInput checkW216 (by omega) h216
  by_cases h224 : i.val < 232
  · exact checkedWideInput checkW224 (by omega) h224
  by_cases h232 : i.val < 240
  · exact checkedWideInput checkW232 (by omega) h232
  exact checkedWideInput checkW240 (by omega) i.isLt

theorem grid_4_6_9_2033 : GridSpan 4 6 9 13 :=
  grid_of_sparse X Y Z B W Q allWords allRows

#print axioms grid_4_6_9_2033
end RectangularH3.FirstAxis469
