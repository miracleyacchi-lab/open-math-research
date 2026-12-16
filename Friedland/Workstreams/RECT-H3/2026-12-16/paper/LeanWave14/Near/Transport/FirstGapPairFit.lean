import FirstGapTransportWide

namespace Friedland.RectH3.FirstGap

/-- A common lower margin for both parities, after removing at most two
triples per receiver. Wide first-gap margins are sufficiently spread out that
the pair stage does not need a sparse monotone routing table. -/
theorem wide_pair_forbidden_fit {a m n margin total s d : ℤ}
    (ha : 116 ≤ a) (hm : 3*a ≤ m) (hn : a ≤ 2*n)
    (hmargin : 4*m - 11*a - 16 ≤ 4*margin)
    (htotal : n*margin ≤ total)
    (hs : s ≤ m+1) (hd : d ≤ m+a) : s+d ≤ total := by
  have h58 : 58 ≤ n := by omega
  have h1 := mul_nonneg (show 0 ≤ n-58 by omega)
     (show 0 ≤ margin by omega)
  have h2 : 2*m+a+1 ≤ 58*margin := by omega
  nlinarith only [h1, h2, htotal, hs, hd]

theorem wide_even_column_margin {a m h margin : ℤ}
    (hh : 4*h ≤ a) (h : m-2*a-3*h+2-6 ≤ margin) :
    4*m-11*a-16 ≤ 4*margin := by omega

theorem wide_odd_column_margin {a m h margin : ℤ}
    (ha : 0 ≤ a) (hh : 4*h ≤ 3*a) (h : m-3*h+2-6 ≤ margin) :
    4*m-11*a-16 ≤ 4*margin := by omega

#print axioms wide_pair_forbidden_fit
#print axioms wide_even_column_margin
#print axioms wide_odd_column_margin

end Friedland.RectH3.FirstGap
