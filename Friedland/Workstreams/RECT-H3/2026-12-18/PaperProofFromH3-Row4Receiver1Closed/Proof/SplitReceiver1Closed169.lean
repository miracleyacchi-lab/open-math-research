import SplitR1Frames169
import SplitR1NestedPhysical169
import SplitR1NestedThirdAligned169
import SplitReceiverSlice166

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166 RectangularH3.SmallWide.Split167
open RectangularH3.SmallWide.Split169
noncomputable section

def r1FillNested (W : R1Data) (t : Tag) : R1SeatCertificate W (.inl t) where
  mid := r1NestedMiddle W.S W.S' W.E W.E' (midRaw W.x) t
  third := fun j => W.z (r1NestedThird t j)
  origin := by
    intro j
    exact r1_nested_origin W.S W.S' W.E W.E' W.alignE W.alignE'
      (midRaw W.x) W.z (r1H0_split W) (r1H14_split W) (r1Pivot14 W (inPart W.E)) (r1Pivot13 W (inPart W.E')) t j
  proj := by
    intro j
    rw [r1F_lit]
    exact congrArg₂ pair (r1_nested_middle_projected W.R W.S W.S' W.E W.E' W.x t j)
      (r1_nested_third_proj W t j)

def r1Ready (W : R1Data) :
    @ReceiverReady 15 66 118 593 m roster next address (midRaw W.x) W.z 1 :=
  r1_ready_of_certs W (r1Certificates W (r1FillNested W))

/-- A common literal configuration for all 1,014 receiver-1 projected
columns, including exact origins of all 286 nested columns. -/
theorem receiver1_ready :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      Nonempty (ReceiverReady roster next address y z 1) := by
  obtain ⟨W⟩ := r1Data_exists finSumFinEquiv
  exact ⟨midRaw W.x,W.z,⟨r1Ready W⟩⟩

/-- Fixes the same marks before every ambient tensor in the full receiver-1
slice. This is an exact physical slice, not only its quotient image. -/
theorem receiver1_full_slice :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118, ∀ u : Ambient 15 66 118,
      (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠1 → u t=0) →
      u ∈ sameRaw roster next address y z := by
  obtain ⟨y,z,⟨W⟩⟩ := receiver1_ready
  exact ⟨y,z,fun u hu => receiver_ready_supported_tensor roster next address y z 1 W u hu⟩

#print axioms r1FillNested
#print axioms receiver1_ready
#print axioms receiver1_full_slice
end
end RectangularH3.SmallWide.Split168
