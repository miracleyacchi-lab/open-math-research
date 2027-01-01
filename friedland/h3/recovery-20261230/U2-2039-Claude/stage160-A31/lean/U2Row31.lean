import U2Num31
import U2Bin31x31x775
import U2Bin31x32x803
import U2Bin31x32x791
import U2Bin31x33x831
import U2Bin31x33x818
import U2Bin31x34x846
import U2Bin31x35x874
import U2Bin31x39x999
import U2Bin31x40x1027
import U2Bin31x40x1014
import U2Bin31x41x1056
import U2Bin31x42x1084
import U2Bin31x42x1070
import U2Bin31x43x1098
import U2Bin31x44x1126
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row31:Reached 31:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=31:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run31 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 31 (31*31-(L 31 31+9))=775 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x31x775) (c:=775) case31x31x775_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 31 (31*31-(L 31 31+10))=763 by decide +kernel] at eq
    subst c
    exact (col colour31x31x763).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 32 (31*32-(L 31 32+9))=803 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x32x803) (c:=803) case31x32x803_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 32 (31*32-(L 31 32+10))=791 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x32x791) (c:=791) case31x32x791_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 33 (31*33-(L 31 33+9))=831 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x33x831) (c:=831) case31x33x831_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 33 (31*33-(L 31 33+10))=818 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x33x818) (c:=818) case31x33x818_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 34 (31*34-(L 31 34+10))=846 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x34x846) (c:=846) case31x34x846_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 35 (31*35-(L 31 35+10))=874 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x35x874) (c:=874) case31x35x874_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 39 (31*39-(L 31 39+9))=999 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x39x999) (c:=999) case31x39x999_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 40 (31*40-(L 31 40+9))=1027 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x40x1027) (c:=1027) case31x40x1027_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 40 (31*40-(L 31 40+10))=1014 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x40x1014) (c:=1014) case31x40x1014_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 41 (31*41-(L 31 41+9))=1056 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x41x1056) (c:=1056) case31x41x1056_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 41 (31*41-(L 31 41+10))=1042 by decide +kernel] at eq
    subst c
    exact (col colour31x41x1042).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 42 (31*42-(L 31 42+9))=1084 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x42x1084) (c:=1084) case31x42x1084_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 42 (31*42-(L 31 42+10))=1070 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x42x1070) (c:=1070) case31x42x1070_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 43 (31*43-(L 31 43+10))=1098 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x43x1098) (c:=1098) case31x43x1098_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 44 (31*44-(L 31 44+10))=1126 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case31x44x1126) (c:=1126) case31x44x1126_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 50 (31*50-(L 31 50+10))=1296 by decide +kernel] at eq
    subst c
    exact exact31x50x1296 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 31 51 (31*51-(L 31 51+10))=1325 by decide +kernel] at eq
    subst c
    exact exact31x51x1325 st

#print axioms row31
end
end RectangularH3.U2Jan
