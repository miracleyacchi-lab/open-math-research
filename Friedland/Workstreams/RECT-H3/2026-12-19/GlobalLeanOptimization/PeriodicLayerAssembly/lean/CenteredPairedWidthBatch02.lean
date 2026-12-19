import CenteredPairedDomain
namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000
theorem ok_31_55 : checkWidth 31 55=true := by decide +kernel
theorem mass_31_55 (c : Nat) (hd : pairedShape 31 55 c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor 31 55 c).a)
    (hgs : (envelopeFor 31 55 c).g∣s) :
    let e := envelopeFor 31 55 c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  paired_shape_mass_of_check 31 55 c hd (paired_check_of_width 31 55 c hd ok_31_55) s hs hgs
#print axioms mass_31_55
end RectangularH3.Centered.ResidueGridAudit
