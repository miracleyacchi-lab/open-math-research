import MidLowerSparse
import MidLowerRow13
import MidLowerRow14
import MidLowerRow15
import MidLowerRow16
import MidLowerRow17
import MidLowerRow18
import MidLowerRow19
import MidLowerRow20
import MidLowerRow21
import MidLowerRow22
import MidLowerRow23
import MidLowerRow24

/-! Exhaustive smallLower field. The lower endpoint c = L + 5 and
upper endpoint c = 2L − 6 are both included at every admissible b.
The certificate does not require an extra condition on E. -/
namespace RectangularH3.Packet.Lower26
set_option maxRecDepth 9000
set_option maxHeartbeats 6000000

theorem lower_grid {a b c : ℕ} (hs : Strict a b c)
    (ha : 13 ≤ a) (hu : a ≤ 24) (hb : b ≤ 64)
    (hl : L a b + 5 ≤ c) (hk : c + 6 ≤ 2 * L a b) :
    GridSpan a b c (expected a b c) := by
  have he : a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact family_grid hs hb hl hk certified13 checked13
  · exact family_grid hs hb hl hk certified14 checked14
  · exact family_grid hs hb hl hk certified15 checked15
  · exact family_grid hs hb hl hk certified16 checked16
  · exact family_grid hs hb hl hk certified17 checked17
  · exact family_grid hs hb hl hk certified18 checked18
  · exact family_grid hs hb hl hk certified19 checked19
  · exact family_grid hs hb hl hk certified20 checked20
  · exact family_grid hs hb hl hk certified21 checked21
  · exact family_grid hs hb hl hk certified22 checked22
  · exact family_grid hs hb hl hk certified23 checked23
  · exact family_grid hs hb hl hk certified24 checked24

theorem smallLower {a b c : ℕ} (hs : Strict a b c)
    (ha : 13 ≤ a) (hu : a ≤ 24) (hb : b ≤ 64)
    (hl : L a b + 5 ≤ c) (hk : c + 6 ≤ 2 * L a b) :
    SpanAt a b c :=
  complex_of_grid (lower_grid hs ha hu hb hl hk)

#print axioms lower_grid
#print axioms smallLower
end RectangularH3.Packet.Lower26
