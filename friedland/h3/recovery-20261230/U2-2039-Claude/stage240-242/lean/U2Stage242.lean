import U2Split241
import U2StageA27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m d H:ℕ}
open Num120

def splitBand242 (a b c:ℕ):Prop:=∃m d H:ℕ,
  5≤a ∧ a≤8 ∧ 38≤d ∧ 24*(d+1)≤m ∧ d+7≤H ∧ 3*H≤m ∧
  b+d=2*expected a b c/a ∧ c=b+d+H ∧ m=expected a b c/a

theorem integer242 (lo:5≤a) (hi:a≤8) (hd:38≤d) (small:24*(d+1)≤m)
    (gap:d+7≤H) (top:3*H≤m) (lt:b+d=2*r/a) (rt:c=b+d+H) (ct:m=r/a)
    {E:ℕ} (total:r+E=a*b) (vol:c*E≤r*L a b):GridSpan a b c r:=by
  have f:=Flex.make lo hi (by omega : 37≤d) top (by omega) lt rt ct
  obtain ⟨P,Q,V,h⟩:=f.parts hd small vol total (by unfold L;omega)
  have z:Split.Data a b c r m d H P Q V:=⟨f,hd,small,gap,top,h⟩
  exact z.grid

theorem grid242 (st:Strict a b c) (p:P a b c) (band:splitBand242 a b c):
    GridSpan a b c (expected a b c):=by
  obtain ⟨_,_,_,lo,hi,hd,sm,gap,top,lt,rt,ct⟩:=band
  have v:=volume st (facts p).2.1
  exact integer242 lo hi hd sm gap top lt rt ct v.1 v.2

theorem closed242:secondPort1113 (onBand (after1267 S) splitBand242):=by
  intro a b c st h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact grid242 st h.1.1 h.1.2

def omit242 (B:ℕ→ℕ→ℕ→Prop) (a b c:ℕ):Prop:=B a b c ∧ ¬splitBand242 a b c

theorem delete242 (B:ℕ→ℕ→ℕ→Prop):
    secondPort1113 (onBand base B) ↔ secondPort1113 (onBand base (omit242 B)):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases ok:splitBand242 a b c
  · exact closed242 st ⟨⟨project g.1.1,ok⟩,g.2⟩
  exact h st ⟨⟨g.1.1,g.1.2,ok⟩,g.2⟩

theorem full242 (k:ℕ) (up:Above k):
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base (omit242 (omit169 rest142))) ∧ secondPort1113 (onBand base (cut160 k)):=
  (full169 k up).trans (and_congr (delete242 _) Iff.rfl)

theorem perfect242:GridSpan 5 2508 2619 6402:=by
  apply integer242 (d:=52) (m:=1280) (H:=59) (E:=6138) <;> decide +kernel

#check integer242
#print axioms integer242
#print axioms perfect242
#print axioms closed242
#print axioms full242
end
end RectangularH3.U2Jan
