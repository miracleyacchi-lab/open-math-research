import Wave17CoreAtlas

namespace RectangularH3.SubmissionWave17
open SubmissionWave16

/-- Replace the short-axis proof interface without loading those data modules
into this wide-axis checking unit. -/
theorem exact_with_short {S : Prop} (h : SmallShort ↔ S) :
    H3Exact ↔ (S ∧ SubmissionWave10.ShortSeedsAbove 12 ∧ NearOpen17 ∧ LongOpen17) := by
  constructor
  · intro h3
    have k := exact_iff_core_atlas.mp h3
    exact ⟨h.mp k.small,k.above12,k.near,k.long⟩
  · intro k
    exact exact_iff_core_atlas.mpr ⟨h.mpr k.1,k.2.1,k.2.2.1,k.2.2.2⟩

#print axioms exact_with_short
end RectangularH3.SubmissionWave17
