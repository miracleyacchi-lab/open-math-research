import U2Num35
import U2Bin35x38x1109
import U2Bin35x38x1094
import U2Bin35x39x1126
import U2Bin35x40x1158
import U2Bin35x46x1350
import U2Bin35x48x1414
import U2Bin35x49x1446
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row35:Reached 35:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=35:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run35 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 35 36 (35*36-(L 35 36+10))=1031 by decide +kernel] at eq
    subst c
    exact exact35x36x1031 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 35 37 (35*37-(L 35 37+10))=1063 by decide +kernel] at eq
    subst c
    exact (col colour35x37x1063).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 35 38 (35*38-(L 35 38+9))=1109 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case35x38x1109) (c:=1109) case35x38x1109_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 35 38 (35*38-(L 35 38+10))=1094 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case35x38x1094) (c:=1094) case35x38x1094_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 35 39 (35*39-(L 35 39+10))=1126 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case35x39x1126) (c:=1126) case35x39x1126_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 35 40 (35*40-(L 35 40+10))=1158 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case35x40x1158) (c:=1158) case35x40x1158_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 35 46 (35*46-(L 35 46+10))=1350 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case35x46x1350) (c:=1350) case35x46x1350_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 35 47 (35*47-(L 35 47+10))=1382 by decide +kernel] at eq
    subst c
    exact (col colour35x47x1382).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 35 48 (35*48-(L 35 48+10))=1414 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case35x48x1414) (c:=1414) case35x48x1414_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 35 49 (35*49-(L 35 49+10))=1446 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case35x49x1446) (c:=1446) case35x49x1446_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim

#print axioms row35
end
end RectangularH3.U2Jan
