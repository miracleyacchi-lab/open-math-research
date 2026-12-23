import AllBreakMixedRows1059
import MixedShortArithmeticGrid1015
import SmallDeficitPlateau0143
import StrictRankRange0143
namespace RectangularH3.Backwards107

theorem grid_of_mixed_break_rows1059 {a b c : ℕ}
    {pal : ℕ → ℕ → ℕ → ℕ → ℕ} (h : mixedBreakRows1059 a b c pal) :
    GridSpan a b c (expected a b c) :=
  grid_of_mixed_short_hit1015 (mixed_short_of_all_phase1015 (all_phase_mixed_of_break_rows1059 h))

def mixedBreakTopHit1059 : ℕ → ℕ → ℕ → Prop := fun a b c =>
  let R:=expected a b c
  let top:=min (Upper a b-1) (R*L a b/(a*b-R))
  ∃ pal : ℕ → ℕ → ℕ → ℕ → ℕ, mixedBreakRows1059 a b top pal

theorem valid_mixed_break_top1059 :
    ∀ {a b c : ℕ}, Strict a b c → mixedBreakTopHit1059 a b c →
      GridSpan a b c (expected a b c) := by
  intro a b c hs h
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  apply small_deficit_grid_from_unchanged_rank_top0143 hs hr hE rfl
  let R:=expected a b c
  let top:=min (Upper a b-1) (R*L a b/(a*b-R))
  obtain ⟨pal,hp⟩:=h
  have hg : GridSpan a b top (expected a b top) := grid_of_mixed_break_rows1059 hp
  obtain ⟨x,y,z,hspan⟩:=hg
  exact ⟨fun t i=>((x t i).val : ℂ),fun t j=>((y t j).val : ℂ),
    fun t k=>((z t k).val : ℂ),hspan⟩

/-- A fully explicit mixed palette, allowing both ordinary and marked owners.
The seven row tests remain the exact natural number ledger. -/
def mixedCanonicalPalette1059 (m b : ℕ) (_prior mi mp mg : ℕ) : ℕ :=
  if mi=m+1 ∧ mp=m+1 then
    if mg=m then 2 else (2*m-b-1)*(2*m+2-b)
  else 0

def mixedCanonicalBreak1059 (a b c : ℕ) : Prop :=
  mixedBreakRows1059 a b c (mixedCanonicalPalette1059 (expected a b c/a) b)

instance mixedCanonicalBreakDecidable1059 (a b c : ℕ) :
    Decidable (mixedCanonicalBreak1059 a b c) := by
  unfold mixedCanonicalBreak1059
  infer_instance

def mixedCanonicalBreakTopHit1059 : ℕ → ℕ → ℕ → Prop := fun a b c =>
  let R:=expected a b c
  let top:=min (Upper a b-1) (R*L a b/(a*b-R))
  mixedCanonicalBreak1059 a b top

theorem valid_mixed_canonical_break_top1059 :
    ∀ {a b c : ℕ}, Strict a b c → mixedCanonicalBreakTopHit1059 a b c →
      GridSpan a b c (expected a b c) := by
  intro a b c hs h
  apply valid_mixed_break_top1059 hs
  exact ⟨_,h⟩

#print axioms valid_mixed_canonical_break_top1059
#print axioms grid_of_mixed_break_rows1059
#print axioms valid_mixed_break_top1059
end RectangularH3.Backwards107
