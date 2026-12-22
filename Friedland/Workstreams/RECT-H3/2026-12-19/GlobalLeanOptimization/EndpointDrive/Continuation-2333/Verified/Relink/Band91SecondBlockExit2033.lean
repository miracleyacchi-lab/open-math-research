import Band91Window11Carry1858
import Band91Window12Carry1858
import Band91Window13Carry1858
import Band91Window14Carry1858
import Band91Window15Carry1858
import Band91Window16Carry1858
import Band91Window17Carry1858
import Band91Window18Carry1858
import Band91Window19Carry1858
import Band91Window20Carry1858
import Band91Window21Carry1858
import Band91BlockTapeR21858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem band91_second_block_zero2033
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (outside : ∀ k : Fin 91, k.val / 24 ≠ 1 → z k = 0)
    (k : Fin 91) (hk : k.val / 24 = 1) : z k = 0 := by
  have h11 := band91_window11_actual_carry1858 z hz outside
  have h12 := band91_window12_actual_carry1858 z hz h11
  have h13 := band91_window13_actual_carry1858 z hz h12
  have h14 := band91_window14_actual_carry1858 z hz h13
  have h15 := band91_window15_actual_carry1858 z hz h14
  have h16 := band91_window16_actual_carry1858 z hz h15
  have h17 := band91_window17_actual_carry1858 z hz h16
  have h18 := band91_window18_actual_carry1858 z hz h17
  have h19 := band91_window19_actual_carry1858 z hz h18
  have h20 := band91_window20_actual_carry1858 z hz h19
  have h21 := band91_window21_actual_carry1858 z hz h20
  exact band_terminal_onesided1818 z 48 48 _ h21 k (by omega)

#print axioms band91_second_block_zero2033
end RectangularH3.LowDeficit.BAND
