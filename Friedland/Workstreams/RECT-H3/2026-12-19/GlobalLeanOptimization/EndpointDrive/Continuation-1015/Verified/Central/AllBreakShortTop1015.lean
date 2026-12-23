import AllPhaseShortTransport1015
import BalancedPhaseBreaks1015
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46

/-- Constant seven tests for arbitrary remainder density and a single common
palette. Every actual balanced cyclic window is read at one of these points. -/
def shortBreakRows1015 (a b c : ℕ) (pal : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  7≤a ∧
  let R:=expected a b c
  ∀ j : Fin 7,
    shortAnyPaletteRow1015 a b c R pal
      (fun n : Fin 6 => (phaseBreak1015 a R j+(n.val+1)*R)/a-
        (phaseBreak1015 a R j+n.val*R)/a)

instance shortAnyPaletteRowDecidableForBreak1015 (a b c R : ℕ)
    (pal : ℕ → ℕ → ℕ → ℕ → ℕ) (x : Fin 6→ℕ) :
    Decidable (shortAnyPaletteRow1015 a b c R pal x) := by
  unfold shortAnyPaletteRow1015
  infer_instance

instance shortBreakRowsDecidable1015 (a b c : ℕ) (pal : ℕ → ℕ → ℕ → ℕ → ℕ) :
    Decidable (shortBreakRows1015 a b c pal) := by
  unfold shortBreakRows1015
  infer_instance

theorem all_phase_short_of_break_rows1015 {a b c : ℕ}
    {pal : ℕ → ℕ → ℕ → ℕ → ℕ} (h : shortBreakRows1015 a b c pal) :
    allPhaseShortHit1015 a b c := by
  obtain ⟨ha,hw⟩:=h
  refine ⟨ha,pal,fun w hphase=>?_⟩
  obtain ⟨j,hj⟩:=phase_word_break_cover1015 (by omega : 0<a) hphase
  let R:=expected a b c
  have he : (fun n : Fin 6=>R/a+(w n).val) =
      (fun n : Fin 6=>(phaseBreak1015 a R j+(n.val+1)*R)/a-
        (phaseBreak1015 a R j+n.val*R)/a) := funext hj
  change shortAnyPaletteRow1015 a b c R pal (fun n=>R/a+(w n).val)
  rw [he]
  exact hw j

theorem grid_of_break_rows1015 {a b c : ℕ}
    {pal : ℕ → ℕ → ℕ → ℕ → ℕ} (h : shortBreakRows1015 a b c pal) :
    GridSpan a b c (expected a b c) :=
  grid_of_all_phase_short1015 (all_phase_short_of_break_rows1015 h)

def shortCanonicalBreak1015 (a b c : ℕ) : Prop :=
  let m:=expected a b c/a
  shortBreakRows1015 a b c (shortMarkPalette0853 m (2*m-b+3))

instance shortCanonicalBreakDecidable1015 (a b c : ℕ) :
    Decidable (shortCanonicalBreak1015 a b c) := by
  unfold shortCanonicalBreak1015
  infer_instance

/-- True rank-top transport, preserving the plateau rank. -/
def shortBreakTopHit1015 : ℕ → ℕ → ℕ → Prop := fun a b c =>
  let R:=expected a b c
  let top:=min (Upper a b-1) (R*L a b/(a*b-R))
  shortCanonicalBreak1015 a b top

theorem valid_short_break_top1015 :
    ∀ {a b c : ℕ}, Strict a b c → shortBreakTopHit1015 a b c →
      GridSpan a b c (expected a b c) := by
  intro a b c hs h
  apply valid_all_phase_short_top1015 hs
  exact all_phase_short_of_break_rows1015 h

#print axioms all_phase_short_of_break_rows1015
#print axioms grid_of_break_rows1015
#print axioms valid_short_break_top1015
end RectangularH3.Backwards107
