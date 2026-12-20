import Literal107
import ThirdGapInterval484107

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- A reusable filter for certified coverage. Carry Cap P through to the
filtered scope, so that adding a new proof never reopens a plateau below it.
Neither an arithmetic hit without a witness nor a backwards implication from
the official statement is acceptable evidence here. -/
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

theorem union_valid {u v : Scope} (hu : Valid u) (hv : Valid v) :
    Valid (fun a b c => u a b c ∨ v a b c) := by
  intro a b c h h'
  exact h'.elim (hu h) (hv h)

def pilot : Scope := fun a b c =>
  a = 23 ∧ 564 ≤ b ∧ b ≤ 1530 ∧ b % 2 = 0 ∧ c = a+b+1

theorem pilot_valid : Valid pilot := by
  rintro a b c _ ⟨rfl,hl,hu,he,rfl⟩
  exact third_gap_even_width_484107 hl hu he

theorem third_without_pilot {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (tail : ThirdTail107 a b → ¬pilot a b (a+b+1) → Goal a b (a+b+1)) :
    Goal a b (a+b+1) := by
  apply third_gap_except_tail107 ha hab
  intro ht
  by_cases hp : pilot a b (a+b+1)
  · obtain ⟨rfl,hl,hu,he,_⟩ := hp
    exact third_gap_even_width_484107 hl hu he
  exact tail ht hp

/-- This equivalence needs exactly the three archived signatures. -/
theorem official_after_pilot (m : Middle) :
    H3Exact ↔ OpenCells (afterHit full pilot) := by
  rw [official_iff_ends, ← all_iff_ends, afterHit_iff pilot_valid]
  exact ⟨cells_of_all, all_of_cells m⟩

def wing (a b : Nat) : Prop := 13 ≤ a ∧ a ≤ 24 ∧ a ≤ b ∧ b ≤ 64

/-- K is the actual membership predicate on (a,b,E) of the old
Middle48.left atlas. The input contract is proved in the historical
sources listed under bind_archive. These are ordinary proof parameters,
not assertions that those modules were freshly linked here. -/
structure Archive (K : Scope) : Prop where
  outside : ∀ {a b c}, Strict a b c → a=4 ∨ deficit a b c ≤ L a b + 6 → Goal a b c
  short9 : ∀ {a b c}, Strict a b c → a ≤ 9 → c ≤ L a b → Goal a b c
  short1011 : ∀ {a b c}, 10 ≤ a → a ≤ 11 → a ≤ b → b < c → c ≤ a+b-2 → Goal a b c
  short12 : ∀ {b c}, Strict 12 b c → c ≤ L 12 b → Goal 12 b c
  wingEarly : ∀ {a b c}, wing a b → Strict a b c → c ≤ L a b + 4 → Goal a b c
  covered : ∀ {a b c}, wing a b → Strict a b c → ¬K a b (deficit a b c) → Goal a b c

def historical (K : Scope) : Scope := fun a b c =>
  (a=4 ∨ deficit a b c ≤ L a b + 6) ∨
  (a ≤ 12 ∧ c ≤ L a b) ∨
  (wing a b ∧ (c ≤ L a b + 4 ∨ ¬K a b (deficit a b c)))

theorem historical_valid {K : Scope} (w : Archive K) : Valid (historical K) := by
  intro a b c hs h
  rcases h with h | ⟨ha,hc⟩ | ⟨hw,hc|hn⟩
  · exact w.outside hs h
  · by_cases h9 : a ≤ 9
    · exact w.short9 hs h9 hc
    by_cases h11 : a ≤ 11
    · exact w.short1011 (by omega) h11 hs.ordered₁ hs.ordered₂ hc
    have eq : a = 12 := by omega
    subst a
    exact w.short12 hs hc
  · exact w.wingEarly hw hs hc
  · exact w.covered hw hs hn

def residual (P K : Scope) : Scope :=
  afterHit P (fun a b c => pilot a b c ∨ historical K a b c)

theorem after_archive {P K : Scope} (m : Middle) (w : Archive K) :
    All P ↔ OpenCells (residual P K) :=
  (afterHit_iff (P:=P) (union_valid pilot_valid (historical_valid w))).trans
    ⟨cells_of_all, all_of_cells m⟩

theorem strict_after_archive {K : Scope} (m : Middle) (w : Archive K) :
    Reference.H3 ↔ OpenCells (residual full K) := by
  rw [Reference.strict_literal, official_iff_ends, ← all_iff_ends]
  exact after_archive m w

theorem child_after_archive {K : Scope} (m : Middle) (w : Archive K) :
    Reference.H2 ↔ OpenCells (residual child K) :=
  Reference.child_literal.trans (after_archive m w)

#print axioms afterHit_iff
#print axioms pilot_valid
#print axioms third_without_pilot
#print axioms official_after_pilot
#print axioms historical_valid
#print axioms strict_after_archive
#print axioms child_after_archive
end RectangularH3.Backwards107
