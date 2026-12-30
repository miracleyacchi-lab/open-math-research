import ClaudeP3Close
import StarGrid1104
import Bridge1084
open RectangularH3 RectangularH3.Backwards107 RectangularH3.U2Sector40
namespace RectangularH3.SmallW.Raw.ClaudeP3
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! Seven of the eight formats of `Tops8Goal`.
02–07: the star model (`starModel1104`, V24 §7, s>3m with R*(s-2m) ≤ d+2 ≤ ...)
gives `Model1084`; `lower1084` gives `Model1063 … 0`; one common ratio p/q
with p*d ≤ q*E and q*r ≤ p*(r-c) closes by `ratio1063`.
08: the same model and two kinds of rows, `flex1084` with k=3, q=4, p=15. -/

theorem g02 : GridSpan 5 19 34 58 := by
  have st:Strict 5 19 34:=⟨by decide,by decide,by decide,by decide⟩
  have eq:deficit 5 19 34=L 5 19+15:=by decide
  have m:Model1084 5 19 (expected 5 19 34) 15 (deficit 5 19 34):=starModel1104 (R:=5) st eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show (58:ℕ)=expected 5 19 34 by decide]
  exact ratio1063 (p:=17) (q:=7) (lower1084 (w:=0) m (by decide)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem g03 : GridSpan 5 20 35 61 := by
  have st:Strict 5 20 35:=⟨by decide,by decide,by decide,by decide⟩
  have eq:deficit 5 20 35=L 5 20+16:=by decide
  have m:Model1084 5 20 (expected 5 20 35) 16 (deficit 5 20 35):=starModel1104 (R:=6) st eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show (61:ℕ)=expected 5 20 35 by decide]
  exact ratio1063 (p:=12) (q:=5) (lower1084 (w:=0) m (by decide)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem g04 : GridSpan 5 21 37 64 := by
  have st:Strict 5 21 37:=⟨by decide,by decide,by decide,by decide⟩
  have eq:deficit 5 21 37=L 5 21+17:=by decide
  have m:Model1084 5 21 (expected 5 21 37) 17 (deficit 5 21 37):=starModel1104 (R:=6) st eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show (64:ℕ)=expected 5 21 37 by decide]
  exact ratio1063 (p:=12) (q:=5) (lower1084 (w:=0) m (by decide)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem g05 : GridSpan 5 22 40 68 := by
  have st:Strict 5 22 40:=⟨by decide,by decide,by decide,by decide⟩
  have eq:deficit 5 22 40=L 5 22+17:=by decide
  have m:Model1084 5 22 (expected 5 22 40) 17 (deficit 5 22 40):=starModel1104 (R:=4) st eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show (68:ℕ)=expected 5 22 40 by decide]
  exact ratio1063 (p:=17) (q:=7) (lower1084 (w:=0) m (by decide)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem g06 : GridSpan 5 23 41 71 := by
  have st:Strict 5 23 41:=⟨by decide,by decide,by decide,by decide⟩
  have eq:deficit 5 23 41=L 5 23+18:=by decide
  have m:Model1084 5 23 (expected 5 23 41) 18 (deficit 5 23 41):=starModel1104 (R:=5) st eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show (71:ℕ)=expected 5 23 41 by decide]
  exact ratio1063 (p:=12) (q:=5) (lower1084 (w:=0) m (by decide)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem g07 : GridSpan 5 25 46 78 := by
  have st:Strict 5 25 46:=⟨by decide,by decide,by decide,by decide⟩
  have eq:deficit 5 25 46=L 5 25+19:=by decide
  have m:Model1084 5 25 (expected 5 25 46) 19 (deficit 5 25 46):=starModel1104 (R:=4) st eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show (78:ℕ)=expected 5 25 46 by decide]
  exact ratio1063 (p:=22) (q:=9) (lower1084 (w:=0) m (by decide)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem g08 : GridSpan 5 38 98 134 := by
  have st:Strict 5 38 98:=⟨by decide,by decide,by decide,by decide⟩
  have eq:deficit 5 38 98=L 5 38+15:=by decide
  have m:Model1084 5 38 (expected 5 38 98) 15 (deficit 5 38 98):=starModel1104 (R:=3) st eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show (134:ℕ)=expected 5 38 98 by decide]
  exact flex1084 (p:=15) (q:=4) (k:=3) m st (by decide) eq rfl (by decide) (by decide)
    (by decide) (by decide) (.inr (by decide)) (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms g02
#print axioms g03
#print axioms g04
#print axioms g05
#print axioms g06
#print axioms g07
#print axioms g08
end RectangularH3.SmallW.Raw.ClaudeP3
