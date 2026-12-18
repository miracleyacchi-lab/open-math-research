import OverlapNumericA17B71C128R1S37
import Mathlib.Tactic.NormNum.Prime
import PairedBindA17B71C128R1S37Receiver
import PairedBindA17B71C128R1S37Succ1
import PairedBindA17B71C128R1S37Donor1
import PairedBindA17B71C128R1S37Tail1
import PairedBindA17B71C128R1S37Succ2
import PairedBindA17B71C128R1S37Donor2
import PairedBindA17B71C128R1S37Tail2

namespace RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.RepChart153
open RectangularH3.SmallWide.Split188

open RectangularH3.SmallWide.Paired186
noncomputable section

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩
abbrev raw := point.map (Int.castRingHom (ZMod 65521))

def first : CheckedTicketCharts194 raw chart₁ :=
  ⟨Succ1.chart,Donor1.chart,Tail1.chart⟩

def second : CheckedTicketCharts194 raw chart₂ :=
  ⟨Succ2.chart,Donor2.chart,Tail2.chart⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
theorem finalReadback : matrixOf OverlapNumericA17B71C128R1S37.normalizedMatrix =
    normalizedSeat raw (frameR1 1).symm pure first.rows second.rows order Receiver.chart.upper := by
  have h : ∀ i j, matrixOf OverlapNumericA17B71C128R1S37.normalizedMatrix i j =
      normalizedSeat raw (frameR1 1).symm pure first.rows second.rows order Receiver.chart.upper i j :=
    by decide +kernel
  exact Matrix.ext h

theorem exactRank : Rank :=
  rank_of_checked_overlap194 raw (lab roster 1) (frameR1 1).symm pure
    chart₁ chart₂ order Receiver.chart first second _ OverlapNumericA17B71C128R1S37.normalized_rank finalReadback

#print axioms exactRank
end
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37
