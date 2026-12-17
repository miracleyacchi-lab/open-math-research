import Target
import PlateauEndpoint

namespace RectangularH3

/-- Exact paper interface with the lower narrow band supplied separately. -/
structure PaperWithoutSmallLower27 : Prop where
  firstAxes : ∀ {a b c}, Strict a b c → a ≤ 12 → SpanAt a b c
  largeFirst : ∀ {a b c}, Strict a b c → 48 ≤ a → SpanAt a b c
  smallWide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  early : ∀ {a b c}, Strict a b c → c ≤ L a b + 4 → SpanAt a b c
  smallDeficit : ∀ {a b c}, Strict a b c → deficit a b c ≤ 3 * b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  outer : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 400 * a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b → b < 400 * a →
    L a b + 5 ≤ c → c ≤ L a b + b → SpanAt a b c
  projective : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b →
    L a b + b < c → SpanAt a b c
  centered : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    2 * L a b ≤ c + 5 → SpanAt a b c

theorem PaperWithoutSmallLower27.assemble (p : PaperWithoutSmallLower27)
    (hl : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
      L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c) : PaperInputs where
  firstAxes := p.firstAxes
  largeFirst := p.largeFirst
  smallWide := p.smallWide
  early := p.early
  smallDeficit := p.smallDeficit
  smallLower := hl
  smallUpper34 := p.smallUpper34
  smallUpper35 := p.smallUpper35
  outer := p.outer
  braid := p.braid
  projective := p.projective
  centered := p.centered
  upper47 := p.upper47

theorem paper_without_smallLower_of_official27 (h : H3Exact) :
    PaperWithoutSmallLower27 := by
  have w {a b c : ℕ} (hs : Strict a b c) : SpanAt a b c :=
    complex_of_grid (exact_iff_grid.mp h a b c hs)
  exact ⟨fun h _ => w h,
    fun h _ => w h,
    fun h _ _ _ => w h,
    fun h _ => w h,
    fun h _ => w h,
    fun h _ _ _ _ _ => w h,
    fun h _ _ _ _ _ _ => w h,
    fun h _ _ _ => w h,
    fun h _ _ _ _ _ _ => w h,
    fun h _ _ _ _ => w h,
    fun h _ _ _ _ _ => w h,
    fun h _ _ _ _ => w h⟩

#print axioms PaperWithoutSmallLower27.assemble
#print axioms paper_without_smallLower_of_official27
end RectangularH3
