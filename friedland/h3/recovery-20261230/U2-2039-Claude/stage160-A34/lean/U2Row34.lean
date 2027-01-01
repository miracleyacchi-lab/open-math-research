import U2Num34
import U2Bin34x39x1105
import U2Bin34x39x1091
import U2Bin34x40x1122
import U2Bin34x41x1153
import U2Bin34x49x1401
import U2Bin34x50x1433
import U2Bin34x51x1464
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row34:Reached 34:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=34:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run34 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 37 (34*37-(L 34 37+10))=1029 by decide +kernel] at eq
    subst c
    exact exact34x37x1029 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 38 (34*38-(L 34 38+10))=1060 by decide +kernel] at eq
    subst c
    exact (col colour34x38x1060).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 39 (34*39-(L 34 39+9))=1105 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case34x39x1105) (c:=1105) case34x39x1105_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 39 (34*39-(L 34 39+10))=1091 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case34x39x1091) (c:=1091) case34x39x1091_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 40 (34*40-(L 34 40+10))=1122 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case34x40x1122) (c:=1122) case34x40x1122_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 41 (34*41-(L 34 41+10))=1153 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case34x41x1153) (c:=1153) case34x41x1153_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 47 (34*47-(L 34 47+10))=1339 by decide +kernel] at eq
    subst c
    exact exact34x47x1339 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 48 (34*48-(L 34 48+10))=1370 by decide +kernel] at eq
    subst c
    exact (col colour34x48x1370).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 49 (34*49-(L 34 49+10))=1401 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case34x49x1401) (c:=1401) case34x49x1401_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 50 (34*50-(L 34 50+10))=1433 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case34x50x1433) (c:=1433) case34x50x1433_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 34 51 (34*51-(L 34 51+10))=1464 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case34x51x1464) (c:=1464) case34x51x1464_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim

#print axioms row34
end
end RectangularH3.U2Jan
