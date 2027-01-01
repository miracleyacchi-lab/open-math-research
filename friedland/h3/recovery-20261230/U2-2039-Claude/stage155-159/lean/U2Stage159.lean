import U2Hits157
import U2Cuts157
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 72000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

theorem small37 (st:Strict 37 b c) (h:base 37 b c) (hb:b≤56)
    (top:c=smallRankHigh0225 37 b (expected 37 b c)) (cap:deficit 37 b c≤3*b)
    (bad:¬effectiveFloorRawPeriodHit560185 37 b c):GridSpan 37 b c (expected 37 b c):=by
  rcases select158 st h hb cap Bare55.rows157 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨hd,rfl|rfl|rfl|rfl|rfl⟩|⟨rfl,hd⟩|⟨rfl,hd|hd⟩
  · have eq:=rank158 st h top hd
    rw [show smallRankHigh0225 37 37 (37*37-(L 37 37+10))=1130 by decide +kernel] at eq
    subst c
    exact (bad hit37x37x1130).elim
  · have eq:=rank158 st h top hd
    rw [show smallRankHigh0225 37 38 (37*38-(L 37 38+10))=1163 by decide +kernel] at eq
    subst c
    exact (bad hit37x38x1163).elim
  · have eq:=rank158 st h top hd
    rw [show smallRankHigh0225 37 44 (37*44-(L 37 44+10))=1366 by decide +kernel] at eq
    subst c
    exact (bad hit37x44x1366).elim
  · have eq:=rank158 st h top hd
    rw [show smallRankHigh0225 37 46 (37*46-(L 37 46+10))=1433 by decide +kernel] at eq
    subst c
    exact (bad hit37x46x1433).elim
  · have eq:=rank158 st h top hd
    rw [show smallRankHigh0225 37 47 (37*47-(L 37 47+10))=1467 by decide +kernel] at eq
    subst c
    exact (bad hit37x47x1467).elim
  · have eq:=rank158 st h top hd
    rw [show smallRankHigh0225 37 55 (37*55-(L 37 55+75))=1020 by decide +kernel] at eq
    subst c
    exact (nobank55x1020 h).elim
  · have eq:=rank158 st h top hd
    rw [show smallRankHigh0225 37 56 (37*56-(L 37 56+76))=1038 by decide +kernel] at eq
    subst c
    exact (nobank56x1038 h).elim
  · have eq:=rank158 st h top hd
    rw [show smallRankHigh0225 37 56 (37*56-(L 37 56+77))=1031 by decide +kernel] at eq
    subst c
    exact (nobank56x1031 h).elim

theorem closed37 :
    secondPort1113 (onBand (after1267 S) (fun a _ _=>37≤a)):=by
  intro a b c st g cap edge _ _ _ _ _ _ _ _ _ _ _ bad _
  have ha:37≤a:=g.1.2
  by_cases big:38≤a
  · exact large_dimension101 st g.1.1 big g.2 cap edge
  have e:a=37:=by omega
  subst a
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  exact small37 st h hb g.2 cap bad

def finite159 (a b c:ℕ):Prop:=finite142 a b c ∧ a≤36

theorem cut159:secondPort1113 (onBand base finite142) ↔ secondPort1113 (onBand base finite159):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases ha:a≤36
  · exact h st ⟨⟨g.1.1,g.1.2,ha⟩,g.2⟩
  exact closed37 st ⟨⟨project g.1.1,by omega⟩,g.2⟩

theorem target159 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base rest142) ∧ secondPort1113 (onBand base finite159):=
  target142.trans (and_congr Iff.rfl cut159)
#check closed37
#print axioms closed37
#check target159
#print axioms target159
end
end RectangularH3.U2Jan
