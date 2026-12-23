import AllPhaseMixedLedger1059
import BalancedPhaseBreaks1015
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46

/-- Constant seven tests for arbitrary remainder density and a single common
palette. Every actual balanced cyclic window is read at one of these points. -/
def mixedBreakRows1059 (a b c : ℕ) (pal : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  7≤a ∧
  let R:=expected a b c
  ∀ j : Fin 7,
    shortAnyMixedPaletteRow1015 a b c R pal
      (fun n : Fin 6 => (phaseBreak1015 a R j+(n.val+1)*R)/a-
        (phaseBreak1015 a R j+n.val*R)/a)

instance shortAnyMixedPaletteRowDecidableForBreak1059 (a b c R : ℕ)
    (pal : ℕ → ℕ → ℕ → ℕ → ℕ) (x : Fin 6→ℕ) :
    Decidable (shortAnyMixedPaletteRow1015 a b c R pal x) := by
  unfold shortAnyMixedPaletteRow1015
  infer_instance

instance mixedBreakRowsDecidable1059 (a b c : ℕ) (pal : ℕ → ℕ → ℕ → ℕ → ℕ) :
    Decidable (mixedBreakRows1059 a b c pal) := by
  unfold mixedBreakRows1059
  infer_instance

theorem all_phase_mixed_of_break_rows1059 {a b c : ℕ}
    {pal : ℕ → ℕ → ℕ → ℕ → ℕ} (h : mixedBreakRows1059 a b c pal) :
    allPhaseMixedHit1015 a b c := by
  obtain ⟨ha,hw⟩:=h
  refine ⟨ha,pal,fun w hphase=>?_⟩
  obtain ⟨j,hj⟩:=phase_word_break_cover1015 (by omega : 0<a) hphase
  let R:=expected a b c
  have he : (fun n : Fin 6=>R/a+(w n).val) =
      (fun n : Fin 6=>(phaseBreak1015 a R j+(n.val+1)*R)/a-
        (phaseBreak1015 a R j+n.val*R)/a) := funext hj
  change shortAnyMixedPaletteRow1015 a b c R pal (fun n=>R/a+(w n).val)
  rw [he]
  exact hw j


#print axioms all_phase_mixed_of_break_rows1059
end RectangularH3.Backwards107
