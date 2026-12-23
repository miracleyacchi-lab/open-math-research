import AllPhaseShortGrid1015
import SmallDeficitPlateau0143
import StrictRankRange0143
namespace RectangularH3.Backwards107

/-- The exact right endpoint of the strict plateau at the expected rank.
The full phase gate is imposed there, not on every smaller c. -/
def allPhaseShortTopHit1015 : ℕ → ℕ → ℕ → Prop := fun a b c =>
  let R:=expected a b c
  let top:=min (Upper a b-1) (R*L a b/(a*b-R))
  allPhaseShortHit1015 a b top

theorem valid_all_phase_short_top1015 :
    ∀ {a b c : ℕ}, Strict a b c → allPhaseShortTopHit1015 a b c →
      GridSpan a b c (expected a b c) := by
  intro a b c hs h
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  apply small_deficit_grid_from_unchanged_rank_top0143 hs hr hE rfl
  let R:=expected a b c
  let top:=min (Upper a b-1) (R*L a b/(a*b-R))
  have hg : GridSpan a b top (expected a b top) := grid_of_all_phase_short1015 h
  obtain ⟨x,y,z,hspan⟩:=hg
  exact ⟨fun t i=>((x t i).val : ℂ),fun t j=>((y t j).val : ℂ),
    fun t k=>((z t k).val : ℂ),hspan⟩

#print axioms valid_all_phase_short_top1015
end RectangularH3.Backwards107
