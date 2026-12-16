import Target
import SplitGridBridge26

/-! Draft assembly of the exact original `PaperInputs` signatures.
Only coverage is implemented here. None of the geometric inputs in
`WideCells`, `OuterCells` or `ThirdCells` is asserted by this module. -/
namespace RectangularH3.PaperRoutes44
open Split26

abbrev Grid (a b c : ℕ) := GridSpan a b c (expected a b c)
abbrev Early := ∀ {a b c}, Strict a b c → c≤L a b+4 → Grid a b c
abbrev Small := ∀ {a b c}, Strict a b c → deficit a b c≤3*b → Grid a b c

structure ThirdCells : Prop where
  lowAxes : ∀ {a b c}, Strict a b c → a≤7 → deficit a b c≤3*b → Grid a b c
  short : ∀ {a b c}, Strict a b c → c≤L a b → Grid a b c
  second : ∀ {a b c}, Strict a b c → 8≤a → deficit a b c≤2*b → Grid a b c
  polesEight : ∀ {b c}, Strict 8 b c → 78≤b → L 8 b<c →
    2*b<deficit 8 b c → deficit 8 b c≤3*b → Grid 8 b c
  bandEight : ∀ {b c}, Strict 8 b c → b≤77 → L 8 b<c →
    2*b<deficit 8 b c → deficit 8 b c≤3*b → Grid 8 b c
  higher : ∀ {a b c}, Strict a b c → 9≤a → 65≤b → L a b<c →
    2*b<deficit a b c → deficit a b c≤3*b → Grid a b c
  atlas : ∀ {a b c}, Strict a b c → 9≤a → b≤64 → L a b<c →
    2*b<deficit a b c → deficit a b c≤3*b → Grid a b c

theorem third_grid (P : ThirdCells) : Small := by
  intro a b c hs he
  by_cases h₀ : a≤7
  · exact P.lowAxes hs h₀ he
  by_cases h₁ : c≤L a b
  · exact P.short hs h₁
  by_cases h₂ : deficit a b c≤2*b
  · exact P.second hs (by omega) h₂
  by_cases h₃ : a=8
  · subst a
    by_cases h₄ : 78≤b
    · exact P.polesEight hs h₄ (by omega) (by omega) he
    exact P.bandEight hs (by omega) (by omega) (by omega) he
  by_cases h₄ : 65≤b
  · exact P.higher hs (by omega) h₄ (by omega) (by omega) he
  exact P.atlas hs (by omega) (by omega) (by omega) (by omega) he

structure WideCells : Prop where
  near12 : ∀ {a b c}, Strict a b c → 13≤a → a≤24 → 65≤b → b≤599 →
    L a b+5≤c → c+6≤2*L a b → Grid a b c
  markedAtlas : ∀ {a b c}, Strict a b c → 13≤a → a≤24 → 65≤b → b≤273 →
    2*L a b≤c+5 → 3*b<deficit a b c → Grid a b c
  narrowFans : ∀ {a b c}, Strict a b c → 13≤a → a≤24 → 274≤b → b≤599 →
    2*L a b≤c+5 → 3*b<deficit a b c → Grid a b c
  nineTwentyFour : ∀ {a b c}, Strict a b c → 13≤a → a≤24 → 600≤b →
    L a b<c → 4*(c-L a b)≤3*b → Grid a b c
  seamNineTwentyFour : ∀ {a b c}, Strict a b c → 13≤a → a≤24 → 600≤b →
    3*b≤4*(c-L a b) → c+6≤2*L a b → Grid a b c
  coreFans : ∀ {a b c}, Strict a b c → 13≤a → a≤24 → 600≤b →
    2*L a b≤c+5 → Grid a b c

theorem wide_grid (early : Early) (small : Small) (P : WideCells)
    {a b c : ℕ} (hs : Strict a b c) (ha : 13≤a) (ha' : a≤24) (hb : 65≤b) :
    Grid a b c := by
  by_cases h₀ : c≤L a b+4
  · exact early hs h₀
  by_cases h₁ : deficit a b c≤3*b
  · exact small hs h₁
  by_cases h₂ : 600≤b
  · by_cases h₃ : 2*L a b≤c+5
    · exact P.coreFans hs ha ha' h₂ h₃
    by_cases h₄ : 4*(c-L a b)≤3*b
    · exact P.nineTwentyFour hs ha ha' h₂ (by omega) h₄
    exact P.seamNineTwentyFour hs ha ha' h₂ (by omega) (by omega)
  by_cases h₃ : c+6≤2*L a b
  · exact P.near12 hs ha ha' hb (by omega) (by omega) h₃
  by_cases h₄ : b≤273
  · exact P.markedAtlas hs ha ha' hb h₄ (by omega) (by omega)
  exact P.narrowFans hs ha ha' (by omega) (by omega) (by omega) (by omega)

structure OuterCells : Prop where
  linearNear : ∀ {a b c}, Strict a b c → 25≤a → a≤47 → 400*a≤b →
    L a b+5≤c → 3*(c-L a b)≤b → Grid a b c
  linearMixed : ∀ {a b c}, Strict a b c → 25≤a → a≤47 → 400*a≤b →
    b≤3*(c-L a b) → 3*b<deficit a b c → Grid a b c

theorem outer_grid (early : Early) (small : Small) (P : OuterCells)
    {a b c : ℕ} (hs : Strict a b c) (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b) :
    Grid a b c := by
  by_cases h₀ : c≤L a b+4
  · exact early hs h₀
  by_cases h₁ : deficit a b c≤3*b
  · exact small hs h₁
  by_cases h₂ : 3*(c-L a b)≤b
  · exact P.linearNear hs ha ha' hb (by omega) h₂
  exact P.linearMixed hs ha ha' hb (by omega) (by omega)

/-- Exact field type: no global restriction on a is added. -/
theorem small_field (P : ThirdCells) {a b c : ℕ} (hs : Strict a b c)
    (he : deficit a b c≤3*b) : SpanAt a b c := complex_of_grid (third_grid P hs he)

/-- Exact field type: no lower bound on c or E is added. -/
theorem wide_field (early : Early) (small : Small) (P : WideCells)
    {a b c : ℕ} (hs : Strict a b c) (ha : 13≤a) (ha' : a≤24) (hb : 65≤b) :
    SpanAt a b c := complex_of_grid (wide_grid early small P hs ha ha' hb)

/-- Exact field type: no additional split on the third axis. -/
theorem outer_field (early : Early) (small : Small) (P : OuterCells)
    {a b c : ℕ} (hs : Strict a b c) (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b) :
    SpanAt a b c := complex_of_grid (outer_grid early small P hs ha ha' hb)

end RectangularH3.PaperRoutes44
