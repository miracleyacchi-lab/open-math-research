import FortyEightEndpoints

/-!
Five disjoint workstreams for the 13-field paper interface. Every field
is a genuine pointwise span obligation. P is a filter on *top* formats;
anything excluded by P needs an actual witness there, not just arithmetic.
-/
namespace RectangularH3.FortyEight

variable {a b c : ℕ}
abbrev Gate := ℕ → ℕ → ℕ → Prop

def CoveredOutside (P : Gate) : Prop :=
  ∀ {a b c}, Endpoint a b c → ¬ P a b c → SpanAt a b c

structure Common : Prop where
  early : ∀ {a b c}, Strict a b c → c ≤ L a b+4 → SpanAt a b c
  thin : ∀ {a b c}, Strict a b c → L a b+5 ≤ c → deficit a b c ≤ 3*b → SpanAt a b c

structure Low (P : Gate) : Prop where
  firstAxes : ∀ {a b c}, Endpoint a b c → P a b c → 7 ≤ a → a ≤ 12 → SpanAt a b c

structure Middle (P : Gate) : Prop where
  smallWide : ∀ {a b c}, Endpoint a b c → P a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  smallLower : ∀ {a b c}, Endpoint a b c → P a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    c+6 ≤ 2*L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Endpoint a b c → P a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2*L a b ≤ c+5 → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Endpoint a b c → P a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2*L a b ≤ c+5 → SpanAt a b c

structure High (P : Gate) : Prop where
  outer : ∀ {a b c}, Endpoint a b c → P a b c → 25 ≤ a → a ≤ 47 → 400*a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Endpoint a b c → P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b →
    b < 400*a → c ≤ L a b+b → SpanAt a b c
  projective : ∀ {a b c}, Endpoint a b c → P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b →
    b < 400*a → L a b+b < c → SpanAt a b c
  centered : ∀ {a b c}, Endpoint a b c → P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    c+6 ≤ 2*L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Endpoint a b c → P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    2*L a b ≤ c+5 → SpanAt a b c

structure Top (P : Gate) : Prop where
  largeFirst : ∀ {a b c}, Endpoint a b c → P a b c → 48 ≤ a → SpanAt a b c

structure Teams (P : Gate) : Prop where
  low : Low P
  middle : Middle P
  high : High P
  top : Top P

variable {P : Gate}

theorem endpoints_of_teams (outside : CoveredOutside P) (h : Teams P)
    (e : Endpoint a b c) : SpanAt a b c := by
  by_cases hp : P a b c
  · by_cases h12 : a ≤ 12
    · exact h.low.firstAxes e hp e.first h12
    by_cases h48 : 48 ≤ a
    · exact h.top.largeFirst e hp h48
    by_cases h24 : a ≤ 24
    · have h13 : 13 ≤ a := by omega
      by_cases h65 : 65 ≤ b
      · exact h.middle.smallWide e hp h13 h24 h65
      by_cases hl : c+6 ≤ 2*L a b
      · exact h.middle.smallLower e hp h13 h24 (by omega) hl
      by_cases h34 : b ≤ 34
      · exact h.middle.smallUpper34 e hp h13 h24 h34 (by omega)
      · exact h.middle.smallUpper35 e hp h13 h24 (by omega) (by omega) (by omega)
    have h25 : 25 ≤ a := by omega
    have h47 : a ≤ 47 := by omega
    by_cases ho : 400*a ≤ b
    · exact h.high.outer e hp h25 h47 ho
    by_cases h4 : 4*a ≤ b
    · by_cases hb : c ≤ L a b+b
      · exact h.high.braid e hp h25 h47 h4 (by omega) hb
      · exact h.high.projective e hp h25 h47 h4 (by omega) (by omega)
    by_cases hl : c+6 ≤ 2*L a b
    · exact h.high.centered e hp h25 h47 (by omega) hl
    · exact h.high.upper47 e hp h25 h47 (by omega) (by omega)
  · exact outside e hp

theorem thick_grid (outside : CoveredOutside P) (h : Teams P)
    (hs : Strict a b c) (hl : L a b+5 ≤ c) (ht : 3*b < deficit a b c) :
    GridSpan a b c (expected a b c) :=
  from_endpoint hs hl ht fun _ e => endpoints_of_teams outside h e

theorem span_of_teams (base : Common) (outside : CoveredOutside P) (h : Teams P)
    (hs : Strict a b c) : SpanAt a b c := by
  by_cases hc : c ≤ L a b+4
  · exact base.early hs hc
  by_cases he : deficit a b c ≤ 3*b
  · exact base.thin hs (by omega) he
  exact complex_of_grid (thick_grid outside h hs (by omega) (by omega))

/-- All 13 fields, including the portions overlapping another assignment.
The input is the pointwise witness function, not a new axiom. -/
theorem paper_of_spans (S : ∀ {a b c}, Strict a b c → SpanAt a b c) : PaperInputs where
  firstAxes h _ := S h
  largeFirst h _ := S h
  smallWide h _ _ _ := S h
  early h _ := S h
  smallDeficit h _ := S h
  smallLower h _ _ _ _ _ := S h
  smallUpper34 h _ _ _ _ _ := S h
  smallUpper35 h _ _ _ _ _ _ := S h
  outer h _ _ _ := S h
  braid h _ _ _ _ _ _ := S h
  projective h _ _ _ _ := S h
  centered h _ _ _ _ _ := S h
  upper47 h _ _ _ _ := S h

theorem paper_of_teams (base : Common) (outside : CoveredOutside P) (h : Teams P) :
    PaperInputs :=
  paper_of_spans (span_of_teams base outside h)

/-- This direction is useful for auditing exactly which cases are requested. -/
theorem teams_of_exact (h : H3Exact) (P : Gate) : Teams P := by
  have s : ∀ {a b c}, Endpoint a b c → SpanAt a b c :=
    fun e => complex_of_grid (exact_iff_grid.mp h _ _ _ e.strict)
  constructor <;> constructor <;> intros <;> apply s <;> assumption

theorem exact_iff_teams (outside : CoveredOutside P) :
    H3Exact ↔ Common ∧ Teams P := by
  constructor
  · intro h
    have s : ∀ {a b c}, Strict a b c → SpanAt a b c :=
      fun hs => complex_of_grid (exact_iff_grid.mp h _ _ _ hs)
    exact ⟨⟨fun hs _ => s hs,fun hs _ _ => s hs⟩,teams_of_exact h P⟩
  · rintro ⟨base,h⟩
    exact official_of_paper_inputs (paper_of_teams base outside h)

#print axioms thick_grid
#print axioms paper_of_teams
#print axioms exact_iff_teams
end RectangularH3.FortyEight
