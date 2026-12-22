import FirstSixRoute0013
namespace RectangularH3

/-- Pointwise reduction using a caller's exact guard Q (in the official
application Q = P ∧ Cap P). Early and smallDeficit are handled first. This
structure is a list of *unproved* geometric inputs, not their verification. -/
structure ReducedLeafInputs0013 (Q : Nat → Nat → Nat → Prop) : Prop where
  early : ∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 → GridSpan a b c (expected a b c)
  smallDeficit : ∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b → GridSpan a b c (expected a b c)
  firstAxes : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    7≤a → a≤12 → GridSpan a b c (expected a b c)
  largeFirst : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    48≤a → GridSpan a b c (expected a b c)
  smallWide : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    13≤a → a≤24 → 65≤b → GridSpan a b c (expected a b c)
  smallLower : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    13≤a → a≤24 → b≤64 → c+6≤2*L a b → GridSpan a b c (expected a b c)
  smallUpper34 : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    13≤a → a≤24 → b≤34 → 2*L a b≤c+5 → GridSpan a b c (expected a b c)
  smallUpper35 : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    13≤a → a≤24 → 35≤b → b≤64 → 2*L a b≤c+5 → GridSpan a b c (expected a b c)
  outer : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    25≤a → a≤47 → 400*a≤b → GridSpan a b c (expected a b c)
  braid : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    25≤a → a≤47 → 4*a≤b → b<400*a → c≤L a b+b → GridSpan a b c (expected a b c)
  projective : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    25≤a → a≤47 → 4*a≤b → b<400*a → L a b+b<c → GridSpan a b c (expected a b c)
  centered : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    25≤a → a≤47 → b<4*a → c+6≤2*L a b → GridSpan a b c (expected a b c)
  upper47 : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    25≤a → a≤47 → b<4*a → 2*L a b≤c+5 → GridSpan a b c (expected a b c)

theorem grid_of_reduced_leaf_inputs0013 {Q : Nat → Nat → Nat → Prop}
    (p : ReducedLeafInputs0013 Q) {a b c : Nat} (hs : Strict a b c)
    (hq : Q a b c) : GridSpan a b c (expected a b c) := by
  by_cases he:c≤L a b+4
  · exact p.early hs hq he
  by_cases hd:deficit a b c≤3*b
  · exact p.smallDeficit hs hq hd
  have hl:L a b+5≤c := by omega
  have hE:3*b<deficit a b c := by omega
  have ha7:7≤a := by
    by_contra! hn
    rcases first_six_routes0013 hs (by omega : a≤6) with h|h
    · exact he h
    · exact hd h
  by_cases ha:a≤12
  · exact p.firstAxes hs hq hl hE ha7 ha
  by_cases h48:48≤a
  · exact p.largeFirst hs hq hl hE h48
  by_cases h24:a≤24
  · have h13:13≤a := by omega
    by_cases h65:65≤b
    · exact p.smallWide hs hq hl hE h13 h24 h65
    have h64:b≤64 := by omega
    by_cases hlow:c+6≤2*L a b
    · exact p.smallLower hs hq hl hE h13 h24 h64 hlow
    have hup:2*L a b≤c+5 := by omega
    by_cases h34:b≤34
    · exact p.smallUpper34 hs hq hl hE h13 h24 h34 hup
    · exact p.smallUpper35 hs hq hl hE h13 h24 (by omega) h64 hup
  · have h25:25≤a := by omega
    have h47:a≤47 := by omega
    by_cases ho:400*a≤b
    · exact p.outer hs hq hl hE h25 h47 ho
    by_cases hw:4*a≤b
    · by_cases ht:c≤L a b+b
      · exact p.braid hs hq hl hE h25 h47 hw (by omega) ht
      · exact p.projective hs hq hl hE h25 h47 hw (by omega) (by omega)
    · by_cases hlow:c+6≤2*L a b
      · exact p.centered hs hq hl hE h25 h47 (by omega) hlow
      · exact p.upper47 hs hq hl hE h25 h47 (by omega) (by omega)

#print axioms grid_of_reduced_leaf_inputs0013
end RectangularH3
