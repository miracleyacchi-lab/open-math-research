# P14 official odd-width first-axis 6 result

RectangularH3.EarlyTransport46.grid_6_odd_short_shift2159 {m : ℕ} (hm : 5≤m) :
  GridSpan 6 (2*m+1) (2*m+6) (6*m+5)

RectangularH3.expected_6_odd_short_shift2159 {m : ℕ} (hm : 5≤m) :
  expected 6 (2*m+1) (2*m+6) = 6*m+5

RectangularH3.Backwards107.official_after_odd6_short_shift2159 :
  H3Exact ↔ Ends scopeAfterOdd6ShortShift2159

P14 = afterHit P13 odd6ShortShiftHit2159. Hit exactly ∃m,5≤m ∧ a=6 ∧ b=2m+1 ∧ c=2m+6. Nonempty consumed point (6,11,16;35) exact Strict ∧ P13 ∧ Cap P13 and ¬P14. Strict/K of the actual transport 2.854/3.506 s; the general physical grid 3.789/3.202 s and exact rank 2.463/2.824 s. No numeric witness generation.

Native/fresh root object identical 15b624e39853915d14a76a2552fe826c7235c4dd881a2fe47e47a8a1ba4f3ff0, source 02ccfc9553c0ee93e5f0517b8d09df0ad4c630e33b405b5810c8b940016e0afa. Fresh strict 3.128s/3424120 KiB; audit 2.229s/3389464 KiB; K 2.866s/3071008 KiB. Standard 3 axioms only. Parent exact P13 OLean 3bbf9246ab53745dc1dad3165e1861d7f42092f7dc592ddce7547a242bf8d7b4.

Seven new paired providers, 6780 main and 11715 companion modules; zero unresolved header frontier, no bare Lean. Exact fresh closure graph SHA256 39c107fa492c23a0e62613e2cffccb74572c4b22bdd7e1529028b51627629152. R1 failed only spelling of P13 declaration (source retained); R2 consumes the exact parent.
