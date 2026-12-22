import Band91Window0CoeffCarry1858
import Band91Window1Carry1858
import Band91Window2Carry1858
import Band91Window3Carry1858
import Band91Window4Carry1858
import Band91Window5Carry1858
import Band91Window6Carry1858
import Band91Window7Carry1858
import Band91Window8Carry1858
import Band91Window9Carry1858
import Band91Window10Carry1858
import Band91BlockTapeR21858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem band91_first_block_zero1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (k : Fin 91) (hk : k.val / 24 = 0) : z k = 0 := by
  have h0 := band91_window0_coeff_carry1858 z hz
  have h1 := band91_window1_actual_carry1858 z hz h0
  have h2 := band91_window2_actual_carry1858 z hz h1
  have h3 := band91_window3_actual_carry1858 z hz h2
  have h4 := band91_window4_actual_carry1858 z hz h3
  have h5 := band91_window5_actual_carry1858 z hz h4
  have h6 := band91_window6_actual_carry1858 z hz h5
  have h7 := band91_window7_actual_carry1858 z hz h6
  have h8 := band91_window8_actual_carry1858 z hz h7
  have h9 := band91_window9_actual_carry1858 z hz h8
  have h10 := band91_window10_actual_carry1858 z hz h9
  exact band_terminal_onesided1818 z 24 24 _ h10 k (by omega)

#print axioms band91_first_block_zero1858
end RectangularH3.LowDeficit.BAND
