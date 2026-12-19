import CenteredPairedDomain
namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000
theorem ok_47_187 : checkWidth 47 187=true := by decide +kernel
theorem mass_47_187 (c : Nat) (hd : pairedShape 47 187 c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor 47 187 c).a)
    (hgs : (envelopeFor 47 187 c).g∣s) :
    let e := envelopeFor 47 187 c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  paired_shape_mass_of_check 47 187 c hd (paired_check_of_width 47 187 c hd ok_47_187) s hs hgs
#print axioms mass_47_187
end RectangularH3.Centered.ResidueGridAudit
