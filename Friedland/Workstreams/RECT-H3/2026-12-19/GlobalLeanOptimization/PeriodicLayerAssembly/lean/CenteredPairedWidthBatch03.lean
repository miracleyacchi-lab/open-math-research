import CenteredPairedDomain
namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000
theorem ok_36_102 : checkWidth 36 102=true := by decide +kernel
theorem mass_36_102 (c : Nat) (hd : pairedShape 36 102 c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor 36 102 c).a)
    (hgs : (envelopeFor 36 102 c).g∣s) :
    let e := envelopeFor 36 102 c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  paired_shape_mass_of_check 36 102 c hd (paired_check_of_width 36 102 c hd ok_36_102) s hs hgs
#print axioms mass_36_102
end RectangularH3.Centered.ResidueGridAudit
