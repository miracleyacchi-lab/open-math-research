import JoinedV1318
namespace RectangularH3.SmallW.Raw
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {a b c d:ℕ}

/-- §7.55, all three rows. The last row uses the earlier differential
inequalities, so no additional rank table enters the statement. -/
theorem section755 (st:Strict a b c) (edge:L a b<c) (eq:deficit a b c=L a b+d)
    (hit:(a=6 ∧ 501≤b ∧ L a b≤d+1 ∧ 20*d≤21*L a b) ∨
         (a=7 ∧ 501≤b ∧ L a b≤d+1 ∧ 4*d≤5*L a b) ∨
         (8≤a ∧ a≤13 ∧ 57≤b ∧ L a b<d ∧ 4*d≤5*L a b)):
    GridSpan a b c (expected a b c):=by
  rcases hit with ⟨rfl,h,l,u⟩|⟨rfl,h,l,u⟩|⟨ha,aa,hb,lo,hi⟩
  · exact SharedBB.allSix st h eq l u
  · exact SharedBB.allSeven st h eq l u
  exact Reduction980.eightThirteen55 st ha aa hb edge eq (by omega) hi

theorem sevenAbove (st:Strict 7 b c) (edge:L 7 b<c) (eq:deficit 7 b c=L 7 b+d)
    (hb:501≤b) (low:L 7 b≤d+1) (hi:50*deficit 7 b c≤129*b):
    GridSpan 7 b c (expected 7 b c):=by
  by_cases h:3*d<4*L 7 b
  · exact SharedBB.allSevenExtra st hb eq low h
  have line:L 7 b=b+5:=by unfold L;omega
  exact BlockZ.sevenZ st (by omega) edge (by omega) hi
#print axioms section755
#print axioms sevenAbove
end RectangularH3.SmallW.Raw
