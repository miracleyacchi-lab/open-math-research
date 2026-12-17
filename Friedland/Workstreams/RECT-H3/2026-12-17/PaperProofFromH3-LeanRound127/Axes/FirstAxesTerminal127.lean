import PaperOrder126
import BoundaryPlateau

/-! Reuse the verified actual upper terminal plateau, not the excluded upper
equality itself, on row 2 of the early-first H3 routing. No other row changes. -/
namespace RectangularH3.Backwards107

/-- The complete type of the original early-first field. -/
def FirstAxesCell (P : Scope) : Prop :=
  ∀ {a b c}, Need P a b c → a ≤ 12 → L a b + 5 ≤ c → Goal a b c

/-- Only the off-terminal part of the first-axes cell needs further work. -/
def FirstAxesOffTerminal (P : Scope) : Prop :=
  ∀ {a b c}, Need P a b c → a ≤ 12 → L a b + 5 ≤ c →
    L a b < deficit a b c → Goal a b c

/-- An actual GridSpan result, with strict input, entirely within row 2.
The inherited lemma produces the marks in the grid of this format. -/
theorem firstAxes_terminal127 {a b c : Nat} (h : Strict a b c)
    (_ha : a ≤ 12) (_hc : L a b + 5 ≤ c) (he : deficit a b c ≤ L a b) :
    Goal a b c :=
  Boundary.strict_terminal_grid h he

theorem firstAxesCell_iff_offTerminal127 {P : Scope} :
    FirstAxesCell P ↔ FirstAxesOffTerminal P := by
  constructor
  · intro h a b c hn ha hc _
    exact h hn ha hc
  · intro h a b c hn ha hc
    by_cases he : deficit a b c ≤ L a b
    · exact firstAxes_terminal127 hn.strict ha hc he
    · exact h hn ha hc (Nat.lt_of_not_ge he)

theorem PaperRows.firstAxesOffTerminal127 {P : Scope} (rows : PaperRows P) :
    FirstAxesOffTerminal P :=
  firstAxesCell_iff_offTerminal127.mp rows.firstAxes

/-- Replace the original first-axes field by the strictly smaller residual.
The other nine fields retain exactly the signatures from PaperOrder126. -/
theorem paperRows_of_offTerminalFirstAxes127 {P : Scope}
    (first : FirstAxesOffTerminal P)
    (other : FirstAxesCell P → PaperRows P) : PaperRows P :=
  other (firstAxesCell_iff_offTerminal127.mpr first)

#print axioms firstAxes_terminal127
#print axioms firstAxesCell_iff_offTerminal127
#print axioms PaperRows.firstAxesOffTerminal127
#print axioms paperRows_of_offTerminalFirstAxes127
end RectangularH3.Backwards107
