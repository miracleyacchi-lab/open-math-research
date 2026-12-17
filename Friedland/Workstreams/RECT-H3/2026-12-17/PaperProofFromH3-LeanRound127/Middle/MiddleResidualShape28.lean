import SmallLowerShape27

namespace RectangularH3

/-- The paper interface after removing exactly its three narrow middle fields.
The wide middle region (b≥65) is still an explicit field. -/
structure PaperWithoutNarrowMiddle28 : Prop where
  firstAxes : ∀ {a b c}, Strict a b c → a ≤ 12 → SpanAt a b c
  largeFirst : ∀ {a b c}, Strict a b c → 48 ≤ a → SpanAt a b c
  smallWide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  early : ∀ {a b c}, Strict a b c → c ≤ L a b + 4 → SpanAt a b c
  smallDeficit : ∀ {a b c}, Strict a b c → deficit a b c ≤ 3 * b → SpanAt a b c
  outer : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 400 * a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b → b < 400 * a →
    L a b + 5 ≤ c → c ≤ L a b + b → SpanAt a b c
  projective : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b →
    L a b + b < c → SpanAt a b c
  centered : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    2 * L a b ≤ c + 5 → SpanAt a b c

theorem paper_middle_reduce28
    (narrow : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c)
    (wide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c) :
    PaperWithoutSmallLower27 ↔ PaperWithoutNarrowMiddle28 := by
  constructor
  · intro p
    exact ⟨p.firstAxes,p.largeFirst,p.smallWide,p.early,p.smallDeficit,p.outer,p.braid,p.projective,p.centered,p.upper47⟩
  · intro p
    exact {
      firstAxes := p.firstAxes
      largeFirst := p.largeFirst
      smallWide := p.smallWide
      early := p.early
      smallDeficit := p.smallDeficit
      smallUpper34 := narrow
      smallUpper35 := wide
      outer := p.outer
      braid := p.braid
      projective := p.projective
      centered := p.centered
      upper47 := p.upper47
    }

#print axioms paper_middle_reduce28
end RectangularH3
