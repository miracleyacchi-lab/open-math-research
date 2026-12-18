import SmallWideCaps148

/-! Restricted to H3 item 4. The finite and unbounded proof obligations
are disjoint; prior row guards are preserved literally. -/
namespace RectangularH3.SmallWide.Caps148
open EarlyTransport46 RectangularH3.Backwards107

/-- Disjoint domains of the fixed smallWide route. These are geometric
obligations, not numerically asserted witnesses. -/
structure Row4Work149 : Prop where
  finiteNear : ∀ {a b c}, Late full a b c → a≤24 → 65≤b → b≤599 →
    c+6≤2*L a b → Goal a b c
  markedAtlas : ∀ {a b c}, Late full a b c → a≤24 → 65≤b → b≤273 →
    2*L a b≤c+5 → Goal a b c
  narrowFans : ∀ {a b c}, Late full a b c → a≤24 → 274≤b → b≤599 →
    2*L a b≤c+5 → Goal a b c
  nineWide : ∀ {a b c}, Late full a b c → a≤24 → 600≤b →
    c+6≤2*L a b → 4*(c-L a b)≤3*b → Goal a b c
  lowerSeamWide : ∀ {a b c}, Late full a b c → a≤24 → 600≤b →
    c+6≤2*L a b → 3*b<4*(c-L a b) → Goal a b c
  coreFansWide : ∀ {a b c}, Late full a b c → a≤24 → 600≤b →
    2*L a b≤c+5 → Goal a b c

theorem row4Work_iff_exact149 : Row4Work149 ↔ ExactRow4 := by
  constructor
  · intro h a b c hc ha hb
    by_cases hz : b≤599
    · by_cases hl : c+6≤2*L a b
      · exact h.finiteNear hc ha hb hz hl
      · have hi : 2*L a b≤c+5 := by omega
        by_cases hb' : b≤273
        · exact h.markedAtlas hc ha hb hb' hi
        · exact h.narrowFans hc ha (by omega) hz hi
    · have hb' : 600≤b := by omega
      by_cases hl : c+6≤2*L a b
      · by_cases hp : 4*(c-L a b)≤3*b
        · exact h.nineWide hc ha hb' hl hp
        · exact h.lowerSeamWide hc ha hb' hl (by omega)
      · exact h.coreFansWide hc ha hb' (by omega)
  · intro h
    constructor
    · exact fun hc ha hb _ _ => h hc ha hb
    · exact fun hc ha hb _ _ => h hc ha hb
    · exact fun hc ha hb _ _ => h hc ha (by omega)
    · exact fun hc ha hb _ _ => h hc ha (by omega)
    · exact fun hc ha hb _ _ => h hc ha (by omega)
    · exact fun hc ha hb _ => h hc ha (by omega)

#print axioms row4Work_iff_exact149
end RectangularH3.SmallWide.Caps148
