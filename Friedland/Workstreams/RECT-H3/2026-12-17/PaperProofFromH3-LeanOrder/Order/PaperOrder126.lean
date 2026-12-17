import Literal107

/-! The paper's *early-first* order, as an equivalent interface to the
archived Lean adapter. This module does not produce any open branch. -/
namespace RectangularH3.Backwards107
open EarlyTransport46

structure PaperRows (P : Scope) : Prop where
  early : ∀ {a b c}, Need P a b c → c ≤ L a b + 4 → Goal a b c
  firstAxes : ∀ {a b c}, Need P a b c → a ≤ 12 → L a b + 5 ≤ c → Goal a b c
  smallDeficit : ∀ {a b c}, Need P a b c → 13 ≤ a → L a b + 5 ≤ c →
    deficit a b c ≤ 3*b → Goal a b c
  largeFirst : ∀ {a b c}, Late P a b c → 48 ≤ a → Goal a b c
  smallWide : ∀ {a b c}, Late P a b c → a ≤ 24 → 65 ≤ b → Goal a b c
  outer : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 400*a ≤ b → Goal a b c
  braid : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    c ≤ L a b + b → Goal a b c
  projective : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    L a b + b < c → Goal a b c
  centered : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    c + 6 ≤ 2*L a b → Goal a b c
  upper47 : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    2*L a b ≤ c + 5 → Goal a b c

theorem paperRows_iff_openCells {P : Scope} : PaperRows P ↔ OpenCells P := by
  constructor
  · intro r
    refine ⟨?_, ?_, r.smallDeficit, r.largeFirst, r.smallWide, r.outer,
      r.braid, r.projective, r.centered, r.upper47⟩
    · intro a b c h ha
      by_cases he : c ≤ L a b + 4
      · exact r.early h he
      · exact r.firstAxes h ha (by omega)
    · intro a b c h _ he
      exact r.early h he
  · intro r
    refine ⟨?_, ?_, r.smallDeficit, r.largeFirst, r.smallWide, r.outer,
      r.braid, r.projective, r.centered, r.upper47⟩
    · intro a b c h he
      by_cases ha : a ≤ 12
      · exact r.firstAxes h ha
      · exact r.early h (by omega) he
    · intro a b c h ha _
      exact r.firstAxes h ha

/-- Full strict statement, given three fixed middle witnesses and the
remaining early-first proof obligations. -/
theorem literal_h3_iff_paperRows (m : Middle) : Reference.H3 ↔ PaperRows full :=
  (Reference.strict_iff_open m).trans paperRows_iff_openCells.symm

/-- The four-exclusion child of H3, not the distinct rectangular H2. -/
theorem literal_child_iff_paperRows (m : Middle) : Reference.H2 ↔ PaperRows child :=
  (Reference.child_iff_open m).trans paperRows_iff_openCells.symm

#print axioms paperRows_iff_openCells
#print axioms literal_h3_iff_paperRows
#print axioms literal_child_iff_paperRows
end RectangularH3.Backwards107
