import CenteredHallAnchorConcrete
namespace RectangularH3.Centered
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
theorem anchor_donor_block_0 :
    (List.range 5).all (fun i => if h : 0+i<pilotA then pilotDonorCheck ⟨0+i,h⟩ else true)=true :=
  by decide +kernel
#print axioms anchor_donor_block_0
end RectangularH3.Centered
