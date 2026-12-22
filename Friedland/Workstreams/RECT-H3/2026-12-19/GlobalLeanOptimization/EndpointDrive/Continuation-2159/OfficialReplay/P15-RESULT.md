# P15 odd tail official root
RectangularH3.Backwards107.official_after_odd_short_tail2159 : H3Exact ↔ Ends scopeAfterOddShortTail2159.
Hit = ∃ h e m : ℕ, 2≤h ∧ 1≤e ∧ e≤3 ∧ h+1≤m ∧ (h*4+e)*(2*(h*4+e)-3)<(4-e)*(4*m+2*(h*4+e)-1) ∧ a=h*4+e ∧ b=2*m+1 ∧ c=2*m+(h*4+e).
GridSpan theorem for all e≥1: RectangularH3.EarlyTransport46.OddShortTail2159.grid_odd_short_tail2159 {h e m : ℕ} (hh : 2≤h) (he : 1≤e) (hm : h+1≤m) : GridSpan (h*4+e) (2*m+1) (2*m+(h*4+e)) ((h*4+e)*m+(3*h+e)).
Explicit old P14 Strict/Scope/Cap witness (9,17,25;79); actual Valid and strict-checked cut.
Strict/audit fresh log:
'RectangularH3.Backwards107.valid_odd_short_tail2159' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.official_after_odd_short_tail2159' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RectangularH3.Backwards107.odd_short_tail_nonempty2159' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=3.310 peakKiB=3431612 exit=0
'RectangularH3.Backwards107.valid_odd_short_tail2159' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.official_after_odd_short_tail2159' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RectangularH3.Backwards107.odd_short_tail_nonempty2159' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.611 peakKiB=3396812 exit=0

Independent:
replaying OfficialAfterOddShortTail2159
wall=2.989 peakKiB=3078772 exit=0

Native/fresh object SHA256 4a66e95c375a6f039b1c6dde19d203d1db07b044df4ecb64c6b44e822f21523c. 6791 main, 11715 companions, fresh graph SHA256 b1615f24d600ed040721bdf0ea2ffed1208910b027432260610d8e87b87e1321. Archive SHA256 c7210fea45411757ec9b36f8f701553cdac99ed35ea6f91d25663ad0b246ab5c.
