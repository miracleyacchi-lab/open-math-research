import U2Stage252
import U2Split256
import U2Split253
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m d H:ℕ}
open Num120

def splitBand257 (a b c:ℕ):Prop:=
  let r:=expected a b c
  let d:=2*r/a-b
  5≤a ∧ a≤8 ∧ 216≤d ∧ 7*(d+1)≤r/a

theorem grid257 (st:Strict a b c) (p:P a b c) (edge:L a b+5≤c) (h:splitBand257 a b c):
    GridSpan a b c (expected a b c):=by
  let r:=expected a b c
  let d:=2*r/a-b
  let m:=r/a
  let H:=c-(b+d)
  obtain ⟨lo,hi,hd,small⟩:=h
  change 216≤d at hd
  change 7*(d+1)≤m at small
  by_cases old:24*(d+1)≤m
  · exact grid252 st p edge ⟨lo,hi,show 38≤d by omega,old⟩
  have lt:b+d=2*r/a:=by unfold d at *;omega
  have rt:c=b+d+H:=by
    have w:=base251 lo edge lt
    unfold H
    omega
  have gap:=gap253 lo hi hd (by omega : m<24*(d+1)) lt rfl rt
  obtain ⟨sum,vol⟩:=volume st (facts p).2.1
  have z:=high253 lo hi (by omega : 38≤d) small lt rfl sum vol
  have top:3*H≤m:=by omega
  have f:Flex a b c r m d H:=Flex.make lo hi (by omega) top (by omega) lt rt rfl
  obtain ⟨P,Q,V,h⟩:=f.parts254 hd small vol sum (by unfold L;omega)
  have y:Split.Roomy a b c r m d H P Q V:=⟨f,hd,small,gap,top,h⟩
  exact y.grid

theorem closed257:secondPort1113 (onBand (after1267 S) splitBand257):=by
  intro a b c st h _ edge _ _ _ _ _ _ _ _ _ _ _ _ _
  exact grid257 st h.1.1 edge h.1.2

def omit257 (B:ℕ→ℕ→ℕ→Prop) (a b c:ℕ):Prop:=B a b c ∧ ¬splitBand257 a b c

theorem delete257 (B:ℕ→ℕ→ℕ→Prop):
    secondPort1113 (onBand base B) ↔ secondPort1113 (onBand base (omit257 B)):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases ok:splitBand257 a b c
  · exact closed257 st ⟨⟨project g.1.1,ok⟩,g.2⟩
  exact h st ⟨⟨g.1.1,g.1.2,ok⟩,g.2⟩

theorem full257 (k:ℕ) (up:Above k):
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base (omit257 (omit252 (omit169 rest142)))) ∧ secondPort1113 (onBand base (cut160 k)):=
  (full252 k up).trans (and_congr (delete257 _) Iff.rfl)



#print axioms closed257
#print axioms full257
end
end RectangularH3.U2Jan
