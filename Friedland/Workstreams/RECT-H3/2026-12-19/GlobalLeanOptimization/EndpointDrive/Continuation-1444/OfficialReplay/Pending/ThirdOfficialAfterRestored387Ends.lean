import ThirdHistoricalNegative387RestoredClosed
import Plateau

/-! The ceiling is evaluated at the literal format.  One may project only
from a larger c having *the same* rank.  The witness is first regarded as
complex; after projection the existing interpolation theorem reselects the
smaller bounded grid, rather than silently reusing an oversized grid.
Domain P can be the whole strict interior, or the live upstream child. -/
namespace RectangularH3.Backwards107
open scoped Nat BigOperators

abbrev Scope := Nat → Nat → Nat → Prop
abbrev Goal (a b c : Nat) := GridSpan a b c (expected a b c)
def All (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → P a b c → Goal a b c

/-- End of a consecutive critical-rank plateau within P. The P check is
essential if a carved-out format interrupts a plateau. -/
def Cap (P : Scope) (a b c : Nat) : Prop :=
  c + 1 < Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c

def Ends (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → P a b c → Cap P a b c → Goal a b c

private theorem reach {P : Scope} {a b : Nat} (n : Nat) :
    ∀ c, Strict a b c → P a b c → Upper a b ≤ c+n →
    ∃ d, c ≤ d ∧ Strict a b d ∧ P a b d ∧ Cap P a b d ∧
      expected a b d = expected a b c := by
  induction n with
  | zero =>
    intro c hs _ hn
    have := hs.upper
    omega
  | succ n ih =>
    intro c hs hp hn
    by_cases hc : Cap P a b c
    · exact ⟨c,le_rfl,hs,hp,hc,rfl⟩
    unfold Cap at hc
    push Not at hc
    obtain ⟨h1,hp1,he⟩ := hc
    have hb := hs.ordered₂
    obtain ⟨d,hcd,hd,pd,cd,ed⟩ :=
      ih (c+1) ⟨hs.first,hs.ordered₁,by omega,h1⟩ hp1 (by omega)
    exact ⟨d,by omega,hd,pd,cd,ed.trans he⟩

theorem all_iff_ends {P : Scope} : All P ↔ Ends P := by
  constructor
  · intro h a b c hs hp _
    exact h a b c hs hp
  intro h a b c hs hp
  obtain ⟨d,hcd,hd,pd,cd,ed⟩ := reach (Upper a b) c hs hp (by omega)
  apply grid_on_smaller_critical_plateau hcd ed.symm
  obtain ⟨x,y,z,hspan⟩ := h a b d hd pd cd
  exact ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
    fun t k => ((z t k).val : ℂ), hspan⟩

def full : Scope := fun _ _ _ => True

theorem official_iff_ends : H3Exact ↔ Ends full := by
  rw [exact_iff_grid, ← all_iff_ends]
  exact ⟨fun h a b c hs _ => h a b c hs, fun h a b c hs => h a b c hs trivial⟩

/-- Literal four exclusions of H3.R1.H2; the H2 here is a child of H3. -/
def child : Scope := fun a b c =>
  (a,c) ≠ (4,b+1) ∧ (a,c) ≠ (5,b+1) ∧
  (∀ k : Nat, (a,b,c) ≠ (4,2*k,2*k+2)) ∧
  (∀ k : Nat, (a,b,c) ≠ (6,2*k,2*k+4))

#print axioms all_iff_ends
#print axioms official_iff_ends
end RectangularH3.Backwards107

namespace RectangularH3.Backwards107
def afterHit (P hit : Scope) : Scope :=
  fun a b c => P a b c ∧ Cap P a b c ∧ ¬hit a b c

def Valid (hit : Scope) : Prop := ∀ {a b c}, Strict a b c → hit a b c → Goal a b c

theorem afterHit_iff {P hit : Scope} (proof : Valid hit) :
    All P ↔ All (afterHit P hit) := by
  constructor
  · intro h a b c hs hp
    exact h a b c hs hp.1
  · intro h
    apply all_iff_ends.mpr
    intro a b c hs hp hc
    by_cases u : hit a b c
    · exact proof hs u
    · exact h a b c hs ⟨hp,hc,u⟩

end RectangularH3.Backwards107
namespace RectangularH3.Backwards107
open RectangularH3.ThirdGapRecovered EarlyTransport46

def finiteNegative387HitNext : Scope :=
  fun a b c => c = a+b+1 ∧ (a,b) ∈ historicalNegative

theorem valid_finite_negative_387_next : Valid finiteNegative387HitNext := by
  rintro a b c _ ⟨rfl,hab⟩
  exact historical_negative_387_closed hab

theorem all_after_finite_negative_387_next {P : Scope} :
    All P ↔ All (afterHit P finiteNegative387HitNext) :=
  afterHit_iff valid_finite_negative_387_next

theorem official_after_finite_negative_387_ends_next :
    H3Exact ↔ Ends (afterHit full finiteNegative387HitNext) :=
  official_iff_ends.trans ((all_iff_ends.symm.trans
    all_after_finite_negative_387_next).trans all_iff_ends)

end RectangularH3.Backwards107
