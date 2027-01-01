import U2Num30
import U2Bin30x30x721
import U2Bin30x31x747
import U2Bin30x31x736
import U2Bin30x32x774
import U2Bin30x33x801
import U2Bin30x33x789
import U2Bin30x34x828
import U2Bin30x34x816
import U2Bin30x35x843
import U2Bin30x36x870
import U2Bin30x38x937
import U2Bin30x39x964
import U2Bin30x40x991
import U2Bin30x41x1019
import U2Bin30x41x1005
import U2Bin30x42x1046
import U2Bin30x43x1073
import U2Bin30x43x1059
import U2Bin30x44x1087
import U2Bin30x45x1114
import U2Bin30x46x1141
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row30:Reached 30:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=30:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run30 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 30 (30*30-(L 30 30+9))=721 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x30x721) (c:=721) case30x30x721_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 31 (30*31-(L 30 31+9))=747 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x31x747) (c:=747) case30x31x747_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 31 (30*31-(L 30 31+10))=736 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x31x736) (c:=736) case30x31x736_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 32 (30*32-(L 30 32+9))=774 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x32x774) (c:=774) case30x32x774_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 32 (30*32-(L 30 32+10))=762 by decide +kernel] at eq
    subst c
    exact (col colour30x32x762).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 33 (30*33-(L 30 33+9))=801 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x33x801) (c:=801) case30x33x801_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 33 (30*33-(L 30 33+10))=789 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x33x789) (c:=789) case30x33x789_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 34 (30*34-(L 30 34+9))=828 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x34x828) (c:=828) case30x34x828_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 34 (30*34-(L 30 34+10))=816 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x34x816) (c:=816) case30x34x816_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 35 (30*35-(L 30 35+10))=843 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x35x843) (c:=843) case30x35x843_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 36 (30*36-(L 30 36+10))=870 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x36x870) (c:=870) case30x36x870_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 38 (30*38-(L 30 38+9))=937 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x38x937) (c:=937) case30x38x937_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 39 (30*39-(L 30 39+9))=964 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x39x964) (c:=964) case30x39x964_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 40 (30*40-(L 30 40+9))=991 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x40x991) (c:=991) case30x40x991_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 41 (30*41-(L 30 41+9))=1019 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x41x1019) (c:=1019) case30x41x1019_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 41 (30*41-(L 30 41+10))=1005 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x41x1005) (c:=1005) case30x41x1005_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 42 (30*42-(L 30 42+9))=1046 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x42x1046) (c:=1046) case30x42x1046_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 42 (30*42-(L 30 42+10))=1032 by decide +kernel] at eq
    subst c
    exact (col colour30x42x1032).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 43 (30*43-(L 30 43+9))=1073 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x43x1073) (c:=1073) case30x43x1073_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 43 (30*43-(L 30 43+10))=1059 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x43x1059) (c:=1059) case30x43x1059_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 44 (30*44-(L 30 44+10))=1087 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x44x1087) (c:=1087) case30x44x1087_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 45 (30*45-(L 30 45+10))=1114 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x45x1114) (c:=1114) case30x45x1114_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 46 (30*46-(L 30 46+10))=1141 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case30x46x1141) (c:=1141) case30x46x1141_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 30 51 (30*51-(L 30 51+10))=1279 by decide +kernel] at eq
    subst c
    exact exact30x51x1279 st

#print axioms row30
end
end RectangularH3.U2Jan
