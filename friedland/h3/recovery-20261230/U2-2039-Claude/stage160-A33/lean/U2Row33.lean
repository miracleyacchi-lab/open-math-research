import U2Num33
import U2Bin33x33x877
import U2Bin33x38x1026
import U2Bin33x40x1100
import U2Bin33x40x1086
import U2Bin33x41x1116
import U2Bin33x42x1146
import U2Bin33x48x1327
import U2Bin33x50x1387
import U2Bin33x51x1418
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row33:Reached 33:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=33:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run33 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 33 (33*33-(L 33 33+10))=877 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case33x33x877) (c:=877) case33x33x877_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 38 (33*38-(L 33 38+10))=1026 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case33x38x1026) (c:=1026) case33x38x1026_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 39 (33*39-(L 33 39+10))=1056 by decide +kernel] at eq
    subst c
    exact (col colour33x39x1056).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 40 (33*40-(L 33 40+9))=1100 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case33x40x1100) (c:=1100) case33x40x1100_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 40 (33*40-(L 33 40+10))=1086 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case33x40x1086) (c:=1086) case33x40x1086_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 41 (33*41-(L 33 41+10))=1116 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case33x41x1116) (c:=1116) case33x41x1116_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 42 (33*42-(L 33 42+10))=1146 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case33x42x1146) (c:=1146) case33x42x1146_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 48 (33*48-(L 33 48+10))=1327 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case33x48x1327) (c:=1327) case33x48x1327_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 49 (33*49-(L 33 49+10))=1357 by decide +kernel] at eq
    subst c
    exact (col colour33x49x1357).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 50 (33*50-(L 33 50+10))=1387 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case33x50x1387) (c:=1387) case33x50x1387_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 33 51 (33*51-(L 33 51+10))=1418 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case33x51x1418) (c:=1418) case33x51x1418_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim

#print axioms row33
end
end RectangularH3.U2Jan
