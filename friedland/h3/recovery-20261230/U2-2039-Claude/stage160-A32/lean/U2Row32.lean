import U2Num32
import U2Bin32x32x832
import U2Bin32x32x819
import U2Bin32x33x848
import U2Bin32x34x876
import U2Bin32x39x1021
import U2Bin32x40x1064
import U2Bin32x41x1093
import U2Bin32x41x1079
import U2Bin32x42x1108
import U2Bin32x43x1137
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row32:Reached 32:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=32:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run32 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 32 (32*32-(L 32 32+9))=832 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case32x32x832) (c:=832) case32x32x832_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 32 (32*32-(L 32 32+10))=819 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case32x32x819) (c:=819) case32x32x819_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 33 (32*33-(L 32 33+10))=848 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case32x33x848) (c:=848) case32x33x848_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 34 (32*34-(L 32 34+10))=876 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case32x34x876) (c:=876) case32x34x876_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 39 (32*39-(L 32 39+10))=1021 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case32x39x1021) (c:=1021) case32x39x1021_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 40 (32*40-(L 32 40+9))=1064 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case32x40x1064) (c:=1064) case32x40x1064_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 40 (32*40-(L 32 40+10))=1050 by decide +kernel] at eq
    subst c
    exact (col colour32x40x1050).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 41 (32*41-(L 32 41+9))=1093 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case32x41x1093) (c:=1093) case32x41x1093_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 41 (32*41-(L 32 41+10))=1079 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case32x41x1079) (c:=1079) case32x41x1079_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 42 (32*42-(L 32 42+10))=1108 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case32x42x1108) (c:=1108) case32x42x1108_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 43 (32*43-(L 32 43+10))=1137 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case32x43x1137) (c:=1137) case32x43x1137_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 49 (32*49-(L 32 49+10))=1312 by decide +kernel] at eq
    subst c
    exact exact32x49x1312 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 50 (32*50-(L 32 50+10))=1342 by decide +kernel] at eq
    subst c
    exact (col colour32x50x1342).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 32 51 (32*51-(L 32 51+10))=1371 by decide +kernel] at eq
    subst c
    exact exact32x51x1371 st

#print axioms row32
end
end RectangularH3.U2Jan
