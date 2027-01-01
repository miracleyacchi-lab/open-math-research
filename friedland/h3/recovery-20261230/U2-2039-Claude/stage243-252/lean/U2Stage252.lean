import U2Split250
import U2Split251
import U2StageA26
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m d H:ℕ}
open Num120

def splitBand252 (a b c:ℕ):Prop:=
  let r:=expected a b c
  let d:=2*r/a-b
  5≤a ∧ a≤8 ∧ 38≤d ∧ 24*(d+1)≤r/a

theorem grid252 (st:Strict a b c) (p:P a b c) (edge:L a b+5≤c) (h:splitBand252 a b c):
    GridSpan a b c (expected a b c):=by
  let r:=expected a b c
  let d:=2*r/a-b
  let m:=r/a
  let H:=c-(b+d)
  obtain ⟨lo,hi,hd,small⟩:=h
  change 38≤d at hd
  change 24*(d+1)≤m at small
  have lt:b+d=2*r/a:=by unfold d at *;omega
  have rt:c=b+d+H:=by
    have w:=base251 lo edge lt
    unfold H
    omega
  have gap:d+3≤H:=by have :=(gap249 lo hi hd lt rt).1;omega
  obtain ⟨sum,vol⟩:=volume st (facts p).2.1
  have z:=high251 lo hi hd small lt rfl sum vol
  have top:9*H≤m:=by omega
  have f:Shift a b c r m d H:=
    ⟨Flex.make lo hi (by omega) (by omega) (by omega) lt (by omega) rfl,gap,rt⟩
  obtain ⟨P,Q,V,h⟩:=f.parts hd small vol sum (by unfold L;omega)
  have y:Split.SmallData a b c r m d H P Q V:=⟨f,hd,small,slack250 f hd,top,h⟩
  exact y.grid

theorem closed252:secondPort1113 (onBand (after1267 S) splitBand252):=by
  intro a b c st h _ edge _ _ _ _ _ _ _ _ _ _ _ _ _
  exact grid252 st h.1.1 edge h.1.2

def omit252 (B:ℕ→ℕ→ℕ→Prop) (a b c:ℕ):Prop:=B a b c ∧ ¬splitBand252 a b c

theorem delete252 (B:ℕ→ℕ→ℕ→Prop):
    secondPort1113 (onBand base B) ↔ secondPort1113 (onBand base (omit252 B)):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases ok:splitBand252 a b c
  · exact closed252 st ⟨⟨project g.1.1,ok⟩,g.2⟩
  exact h st ⟨⟨g.1.1,g.1.2,ok⟩,g.2⟩

theorem full252 (k:ℕ) (up:Above k):
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base (omit252 (omit169 rest142))) ∧ secondPort1113 (onBand base (cut160 k)):=
  (full169 k up).trans (and_congr (delete252 _) Iff.rfl)


theorem target252:
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base (omit252 (omit169 rest142))) ∧ secondPort1113 (onBand base (cut160 26)):=
  full252 26 above26

#print axioms closed252
#check target252
#print axioms target252
end
end RectangularH3.U2Jan
