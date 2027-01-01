import U2Stage47
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
variable {a b c d:ℕ}

def finite48 (a b c:ℕ) : Prop := finite22 a b c ∧ b≤500

theorem reduce48 (st:Strict a b c) (h:base a b c) (old:finite39 a b c)
    (bad:¬GridSpan a b c (expected a b c)) : finite48 a b c := by
  refine ⟨old.1.1.1,?_⟩
  by_contra! lowb
  have hb:501≤b:=lowb
  have ha:12≤a:=(old.1.1.2 hb).1
  have diag:newDiagonal a b c:=by
    rcases old.1.1.1.1.1.1.2 with s|u|v
    · unfold short at s;omega
    · have :=u.1;omega
    exact v
  have main:=diag.1.2.2.2.2.2.2.2
  rcases main with low|⟨_,_,big,sm,_⟩
  · omega
  obtain ⟨_,eq,_,_,_⟩:=facts (project h)
  exact bad (middle47 st big eq (old.1.1.2 hb).2.1 sm (old.2 hb).1)

theorem finite_iff48 :
    secondPort1113 (onBand base finite39) ↔ secondPort1113 (onBand base finite48) := by
  constructor
  · intro h a b c st g
    have low:=g.1.2.2
    have newer:finite39 a b c:=
      ⟨⟨⟨g.1.2.1,fun b0=>by omega⟩,fun b0=>by omega⟩,fun b0=>by omega⟩
    exact h st ⟨⟨g.1.1,newer⟩,g.2⟩
  intro h a b c st g cap edge
  by_cases grid:GridSpan a b c (expected a b c)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact grid
  exact h st ⟨⟨g.1.1,reduce48 st g.1.1 g.1.2 grid⟩,g.2⟩ cap edge

theorem target48 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central24) ∧ secondPort1113 (onBand base finite48) :=
  target39.trans (and_congr Iff.rfl finite_iff48)

#print axioms reduce48
#print axioms finite_iff48
#check target48
#print axioms target48
end RectangularH3.U2Jan
