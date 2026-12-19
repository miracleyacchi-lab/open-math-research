import CenteredPairedDomain
namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000
theorem ok_42_139 : checkWidth 42 139=true := by decide +kernel
theorem mass_42_139 (c : Nat) (hd : pairedShape 42 139 c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor 42 139 c).a)
    (hgs : (envelopeFor 42 139 c).g∣s) :
    let e := envelopeFor 42 139 c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  paired_shape_mass_of_check 42 139 c hd (paired_check_of_width 42 139 c hd ok_42_139) s hs hgs
#print axioms mass_42_139
end RectangularH3.Centered.ResidueGridAudit
