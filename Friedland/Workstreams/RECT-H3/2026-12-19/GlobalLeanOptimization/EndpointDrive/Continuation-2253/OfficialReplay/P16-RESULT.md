# Odd width / a=4h — parent P15

RectangularH3.EarlyTransport46.OddFourBlock2159.grid_odd_four_blocks2159
  {h m : ℕ} (hh : 2≤h) (hm : h+1≤m) :
  GridSpan (h*4) (2*m+1) (2*m+h*4) ((h*4)*m+3*h)

Strict7.266s/2715840 KiB, audit2.463s/2642880 KiB, K3.655s/2340032 KiB, standard three only. Source SHA58e3a0acc51630744d25fab5fa479cc9767a7b9475a4a8c6993149adb80c93be, object41cfbab8326519e2b536b6b2289e4c750b4b45a36afd81d767a136077f855eed. Real grouped block rosters/allocations, not dense numerical geometry.

RectangularH3.odd_four_rank_gate2159 {h m : ℕ} (hh : 2≤h) :
  expected (h*4) (2*m+1) (2*m+h*4) = (h*4)*m+3*h ↔ (h-1)*(8*h-1)<4*m+2*h
The inequality is strict, and geometry uses the separate lower bound m≥h+1.

RectangularH3.Backwards107.odd_four_164560_live_p15_2159 :
  Strict 16 45 60 ∧ scopeAfterOddShortTail2159 16 45 60 ∧ Cap scopeAfterOddShortTail2159 16 45 60
Object8c18377dd7d5e25cc37b02a08aeca2d3c94eb0644c40d848614e2f961bedfd2b. Exact prior nonempty (16,45,60;364); PureNumericRoster impossible by actual checked aggregate weighted endpoint, not assumed from absence of a search result. This confirms early leaf at P15, not a separate largeFirst-live example.

P16 cut consumes these verified points in OddFourCutP15/OddFourShortShiftCut2159.lean, after the real official_after_odd_short_tail2159. Pending separate native/fresh receipt appended below only if accepted.

RectangularH3.Backwards107.official_after_odd_four_short_shift2159 :
  H3Exact ↔ Ends scopeAfterOddFourShortShift2159

P16 = afterHit P15 oddFourShortShiftHit2159 with the same h,m, strict rank gate and (a,b,c)=(h*4,2*m+1,2*m+h*4). Exact P15 nonempty (16,45,60;364). Native/fresh object identical SHA256 8fab2f402481a8baac2bad81c50b6d4b62e3f0546c9f423d86f3cec4270d819c, source a249f7920abd2e9e3b84eb063aa211b2596236aedbb4d6db5b437b04a47cb5a5. Fresh strict2.628s/3436704 KiB, audit2.466s/3400248 KiB, K4.042s/3081860 KiB. Allowed three axioms only. Exact closure 6800 main/11715 companions, nine new actual paired providers, zero unresolved headers/bare Lean. Graph SHA256 88d2af9a14472c591d600ffcc538f75dd842aa8ebb80ce87fe17c18efcbec674. Delta ../H3-OddFourShortShift-2159-ExactDelta.tar.gz.
