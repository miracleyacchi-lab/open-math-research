import PairedBindA17B71C128R1S37FinalRead198Block0
import PairedBindA17B71C128R1S37FinalRead198Block1
import PairedBindA17B71C128R1S37FinalRead198Block2
import PairedBindA17B71C128R1S37FinalRead198Block3
import PairedBindA17B71C128R1S37FinalRead198Block4
import PairedBindA17B71C128R1S37FinalRead198Block5
import PairedBindA17B71C128R1S37FinalRead198Block6
import PairedBindA17B71C128R1S37FinalRead198Block7
import PairedBindA17B71C128R1S37FinalRead198Block8
import PairedBindA17B71C128R1S37FinalRead198Block9

namespace RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.RepChart153 RectangularH3.SmallWide.Split188
open RectangularH3.SmallWide.Paired186
noncomputable section
local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem finalReadback : matrixOf OverlapNumericA17B71C128R1S37.normalizedMatrix =
    normalizedSeat raw (frameR1 1).symm pure first.rows second.rows order Receiver.chart.upper := by
  ext i j
  apply ZMod.val_injective 65521
  have h : i.val/3 < 10 := by have hi : i.val<29 := i.isLt; omega
  have all (t : Fin 10) : ∀ i : Fin 29, i.val/3=t.val → ∀ j : Fin 29,
      ZMod.val (matrixOf OverlapNumericA17B71C128R1S37.normalizedMatrix i j) = ZMod.val (normalizedSeat raw (frameR1 1).symm pure first.rows second.rows order Receiver.chart.upper i j) := by
    fin_cases t
    · exact literal_final_0
    · exact literal_final_1
    · exact literal_final_2
    · exact literal_final_3
    · exact literal_final_4
    · exact literal_final_5
    · exact literal_final_6
    · exact literal_final_7
    · exact literal_final_8
    · exact literal_final_9
  exact all ⟨i.val/3,h⟩ i rfl j

theorem exactRank : Rank :=
  rank_of_checked_overlap194 raw (lab roster 1) (frameR1 1).symm pure
    chart₁ chart₂ order Receiver.chart first second _ OverlapNumericA17B71C128R1S37.normalized_rank finalReadback

#print axioms exactRank
end
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37
