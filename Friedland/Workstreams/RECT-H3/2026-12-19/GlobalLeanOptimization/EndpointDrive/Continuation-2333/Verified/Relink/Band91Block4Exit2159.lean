import Band91Window33Carry1858
import Band91Window34Carry1858
import Band91Window35Carry1858
import Band91Window36Carry1858
import Band91Window37Carry1858
import Band91Window38Carry1858
import Band91Window39Carry1858
import Band91Window40Carry1858
import Band91Window41Carry1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem band91_block4_zero_2159
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (outside : ∀ k : Fin 91, k.val / 24 ≠ 3 → z k = 0)
    (k : Fin 91) (_hk : k.val / 24 = 3) : z k = 0 := by
  have h33 := band91_window33_actual_carry1858 z hz outside
  have h34 := band91_window34_actual_carry1858 z hz h33
  have h35 := band91_window35_actual_carry1858 z hz h34
  have h36 := band91_window36_actual_carry1858 z hz h35
  have h37 := band91_window37_actual_carry1858 z hz h36
  have h38 := band91_window38_actual_carry1858 z hz h37
  have h39 := band91_window39_actual_carry1858 z hz h38
  have h40 := band91_window40_actual_carry1858 z hz h39
  have h41 := band91_window41_actual_carry1858 z hz h40
  exact band_terminal_onesided1818 z 91 91 _ h41 k (by have := k.isLt; omega)

#print axioms band91_block4_zero_2159
end RectangularH3.LowDeficit.BAND
