import Band91Window22Carry1858
import Band91Window23Carry1858
import Band91Window24Carry1858
import Band91Window25Carry1858
import Band91Window26Carry1858
import Band91Window27Carry1858
import Band91Window28Carry1858
import Band91Window29Carry1858
import Band91Window30Carry1858
import Band91Window31Carry1858
import Band91Window32Carry1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem band91_block3_zero_2159
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (outside : ∀ k : Fin 91, k.val / 24 ≠ 2 → z k = 0)
    (k : Fin 91) (_hk : k.val / 24 = 2) : z k = 0 := by
  have h22 := band91_window22_actual_carry1858 z hz outside
  have h23 := band91_window23_actual_carry1858 z hz h22
  have h24 := band91_window24_actual_carry1858 z hz h23
  have h25 := band91_window25_actual_carry1858 z hz h24
  have h26 := band91_window26_actual_carry1858 z hz h25
  have h27 := band91_window27_actual_carry1858 z hz h26
  have h28 := band91_window28_actual_carry1858 z hz h27
  have h29 := band91_window29_actual_carry1858 z hz h28
  have h30 := band91_window30_actual_carry1858 z hz h29
  have h31 := band91_window31_actual_carry1858 z hz h30
  have h32 := band91_window32_actual_carry1858 z hz h31
  exact band_terminal_onesided1818 z 72 72 _ h32 k (by have := k.isLt; omega)

#print axioms band91_block3_zero_2159
end RectangularH3.LowDeficit.BAND
