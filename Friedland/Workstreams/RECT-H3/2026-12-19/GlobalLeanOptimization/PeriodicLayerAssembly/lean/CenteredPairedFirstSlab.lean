import CenteredProductionA25B025
import CenteredProductionA25B027
import CenteredProductionA25B029
import CenteredProductionA25B031
import CenteredProductionA25B033
import CenteredProductionA25B035

namespace RectangularH3.Centered.ResidueGridAudit

/-- All allowed third dimensions in twelve consecutive widths, with no
per-donor checkpoint data. -/
theorem paired_first_slab_width {b : Nat} (hb : 25≤b) (ht : b<37) : checkWidth 25 b=true := by
  by_cases h₁ : b<27
  · exact width_of_range range_25_25_ok hb h₁
  by_cases h₂ : b<29
  · exact width_of_range range_25_27_ok (by omega) h₂
  by_cases h₃ : b<31
  · exact width_of_range range_25_29_ok (by omega) h₃
  by_cases h₄ : b<33
  · exact width_of_range range_25_31_ok (by omega) h₄
  by_cases h₅ : b<35
  · exact width_of_range range_25_33_ok (by omega) h₅
  exact width_of_range range_25_35_ok (by omega) ht

theorem paired_first_slab_mass {b c : Nat} (hb : 25≤b) (ht : b<37)
    (hd : pairedShape 25 b c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor 25 b c).a)
    (hgs : (envelopeFor 25 b c).g∣s) :
    let e := envelopeFor 25 b c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  paired_shape_mass_of_check 25 b c hd
    (paired_check_of_width 25 b c hd (paired_first_slab_width hb ht)) s hs hgs

#print axioms paired_first_slab_mass
end RectangularH3.Centered.ResidueGridAudit
