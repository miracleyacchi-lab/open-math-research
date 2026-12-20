import G29TemporalCompact01L
import G29Temporal32At8_01L
namespace RectangularH3.Krylov
open TemporalCompact01L

/-- The second packed chunk starts at exactly the first certified end state,
and uses the same scaled matrix and observer. -/
theorem temporal01L_adjacent_tapes :
    lastTape = G29Temporal32At8_01L.firstTape ∧
    rowTape = G29Temporal32At8_01L.rowTape ∧
    obsTape = G29Temporal32At8_01L.obsTape ∧
    n = G29Temporal32At8_01L.n := by decide +kernel

theorem temporal01L_boundary_at8 (i : ℕ) :
    getLast i = G29Temporal32At8_01L.getFirst i := by
  unfold getLast G29Temporal32At8_01L.getFirst readTape G29Temporal32At8_01L.readTape
  rw [temporal01L_adjacent_tapes.1]

#print axioms temporal01L_adjacent_tapes
#print axioms temporal01L_boundary_at8
end RectangularH3.Krylov
