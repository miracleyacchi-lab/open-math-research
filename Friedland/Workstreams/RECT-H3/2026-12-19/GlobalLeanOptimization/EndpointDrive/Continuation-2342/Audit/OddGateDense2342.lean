import OddBudgetCanonical2342
import OfficialOddPencil2320

namespace RectangularH3.OddBudget2342
open ShortPencil.Wide Backwards107

def oddGateCanonical (a b c r : ℕ) : Prop :=
  a≤b ∧ c%2=1 ∧
  let t := minOwners a b (L a b) r
  let u := maxSingleton a (c/2) r t
  t≤a ∧ (c/2)*t≤r ∧ (a-u)*(b-u)≤r-u

theorem oddGate_iff_canonical2342 {a b c r : ℕ} (hL : 0<L a b) :
    OddGate2320 a b c r ↔ oddGateCanonical a b c r := by
  constructor
  · rintro ⟨hab,hodd,h⟩
    exact ⟨hab,hodd,(canonical_odd_budget a b (L a b) (c/2) r hL hab).mp h⟩
  · rintro ⟨hab,hodd,h⟩
    exact ⟨hab,hodd,(canonical_odd_budget a b (L a b) (c/2) r hL hab).mpr h⟩

def oddPencilCanonical (a b c : ℕ) : Prop :=
  let r := expected a b c
  oddGateCanonical a b c r ∨ oddGateCanonical a c b r ∨ oddGateCanonical b c a r

/-- Exact restatement of the existing P30 cut, not an additional exclusion.
One canonical pair of budgets per orientation replaces search. -/
theorem oddPencilActual_iff_canonical2342 {a b c : ℕ} (hs : Strict a b c) :
    oddPencilActualHit2320 a b c ↔ oddPencilCanonical a b c := by
  have ha := hs.first
  have hab := hs.ordered₁
  have hbc := hs.ordered₂
  have h₁ : 0<L a b := by unfold L; omega
  have h₂ : 0<L a c := by unfold L; omega
  have h₃ : 0<L b c := by unfold L; omega
  dsimp only [oddPencilActualHit2320, oddPencilCanonical]
  rw [oddGate_iff_canonical2342 h₁,oddGate_iff_canonical2342 h₂,oddGate_iff_canonical2342 h₃]

#print axioms oddPencilActual_iff_canonical2342

end RectangularH3.OddBudget2342
