import U2Num29
import U2Bin29x29x668
import U2Bin29x30x694
import U2Bin29x31x720
import U2Bin29x32x746
import U2Bin29x32x734
import U2Bin29x33x772
import U2Bin29x34x798
import U2Bin29x34x786
import U2Bin29x35x824
import U2Bin29x35x812
import U2Bin29x36x837
import U2Bin29x37x876
import U2Bin29x37x864
import U2Bin29x38x902
import U2Bin29x39x929
import U2Bin29x40x955
import U2Bin29x41x982
import U2Bin29x42x1008
import U2Bin29x43x1034
import U2Bin29x44x1061
import U2Bin29x44x1047
import U2Bin29x45x1073
import U2Bin29x46x1100
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row29:Reached 29:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=29:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run29 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 29 (29*29-(L 29 29+9))=668 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x29x668) (c:=668) case29x29x668_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 30 (29*30-(L 29 30+9))=694 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x30x694) (c:=694) case29x30x694_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 31 (29*31-(L 29 31+9))=720 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x31x720) (c:=720) case29x31x720_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 32 (29*32-(L 29 32+9))=746 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x32x746) (c:=746) case29x32x746_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 32 (29*32-(L 29 32+10))=734 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x32x734) (c:=734) case29x32x734_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 33 (29*33-(L 29 33+9))=772 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x33x772) (c:=772) case29x33x772_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 33 (29*33-(L 29 33+10))=760 by decide +kernel] at eq
    subst c
    exact (col colour29x33x760).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 34 (29*34-(L 29 34+9))=798 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x34x798) (c:=798) case29x34x798_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 34 (29*34-(L 29 34+10))=786 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x34x786) (c:=786) case29x34x786_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 35 (29*35-(L 29 35+9))=824 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x35x824) (c:=824) case29x35x824_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 35 (29*35-(L 29 35+10))=812 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x35x812) (c:=812) case29x35x812_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 36 (29*36-(L 29 36+10))=837 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x36x837) (c:=837) case29x36x837_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 37 (29*37-(L 29 37+9))=876 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x37x876) (c:=876) case29x37x876_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 37 (29*37-(L 29 37+10))=864 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x37x864) (c:=864) case29x37x864_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 38 (29*38-(L 29 38+9))=902 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x38x902) (c:=902) case29x38x902_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 39 (29*39-(L 29 39+9))=929 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x39x929) (c:=929) case29x39x929_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 40 (29*40-(L 29 40+9))=955 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x40x955) (c:=955) case29x40x955_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 41 (29*41-(L 29 41+9))=982 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x41x982) (c:=982) case29x41x982_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 42 (29*42-(L 29 42+9))=1008 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x42x1008) (c:=1008) case29x42x1008_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 42 (29*42-(L 29 42+10))=994 by decide +kernel] at eq
    subst c
    exact exact29x42x994 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 43 (29*43-(L 29 43+9))=1034 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x43x1034) (c:=1034) case29x43x1034_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 43 (29*43-(L 29 43+10))=1021 by decide +kernel] at eq
    subst c
    exact (col colour29x43x1021).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 44 (29*44-(L 29 44+9))=1061 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x44x1061) (c:=1061) case29x44x1061_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 44 (29*44-(L 29 44+10))=1047 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x44x1047) (c:=1047) case29x44x1047_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 45 (29*45-(L 29 45+10))=1073 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x45x1073) (c:=1073) case29x45x1073_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 29 46 (29*46-(L 29 46+10))=1100 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case29x46x1100) (c:=1100) case29x46x1100_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim

#print axioms row29
end
end RectangularH3.U2Jan
