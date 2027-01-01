import U2Num28
import U2Bin28x28x607
import U2Bin28x28x597
import U2Bin28x29x653
import U2Bin28x29x642
import U2Bin28x29x632
import U2Bin28x30x667
import U2Bin28x31x692
import U2Bin28x32x717
import U2Bin28x33x742
import U2Bin28x33x731
import U2Bin28x34x767
import U2Bin28x35x793
import U2Bin28x35x780
import U2Bin28x36x818
import U2Bin28x36x806
import U2Bin28x37x831
import U2Bin28x38x868
import U2Bin28x38x856
import U2Bin28x39x894
import U2Bin28x40x919
import U2Bin28x41x945
import U2Bin28x42x970
import U2Bin28x43x996
import U2Bin28x44x1021
import U2Bin28x45x1033
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row28:Reached 28:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=28:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run28 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 28 (28*28-(L 28 28+9))=618 by decide +kernel] at eq
    subst c
    exact (col colour28x28x618).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 28 (28*28-(L 28 28+10))=607 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x28x607) (c:=607) case28x28x607_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 28 (28*28-(L 28 28+11))=597 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x28x597) (c:=597) case28x28x597_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 29 (28*29-(L 28 29+8))=653 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x29x653) (c:=653) case28x29x653_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 29 (28*29-(L 28 29+9))=642 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x29x642) (c:=642) case28x29x642_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 29 (28*29-(L 28 29+10))=632 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x29x632) (c:=632) case28x29x632_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 29 (28*29-(L 28 29+11))=621 by decide +kernel] at eq
    subst c
    exact (col colour28x29x621).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 30 (28*30-(L 28 30+9))=667 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x30x667) (c:=667) case28x30x667_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 31 (28*31-(L 28 31+9))=692 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x31x692) (c:=692) case28x31x692_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 32 (28*32-(L 28 32+9))=717 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x32x717) (c:=717) case28x32x717_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 33 (28*33-(L 28 33+9))=742 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x33x742) (c:=742) case28x33x742_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 33 (28*33-(L 28 33+10))=731 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x33x731) (c:=731) case28x33x731_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 34 (28*34-(L 28 34+9))=767 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x34x767) (c:=767) case28x34x767_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 34 (28*34-(L 28 34+10))=756 by decide +kernel] at eq
    subst c
    exact (col colour28x34x756).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 35 (28*35-(L 28 35+9))=793 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x35x793) (c:=793) case28x35x793_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 35 (28*35-(L 28 35+10))=780 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x35x780) (c:=780) case28x35x780_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 36 (28*36-(L 28 36+9))=818 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x36x818) (c:=818) case28x36x818_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 36 (28*36-(L 28 36+10))=806 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x36x806) (c:=806) case28x36x806_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 37 (28*37-(L 28 37+9))=843 by decide +kernel] at eq
    subst c
    exact (col colour28x37x843).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 37 (28*37-(L 28 37+10))=831 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x37x831) (c:=831) case28x37x831_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 38 (28*38-(L 28 38+9))=868 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x38x868) (c:=868) case28x38x868_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 38 (28*38-(L 28 38+10))=856 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x38x856) (c:=856) case28x38x856_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 39 (28*39-(L 28 39+9))=894 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x39x894) (c:=894) case28x39x894_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 40 (28*40-(L 28 40+9))=919 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x40x919) (c:=919) case28x40x919_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 41 (28*41-(L 28 41+9))=945 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x41x945) (c:=945) case28x41x945_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 42 (28*42-(L 28 42+9))=970 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x42x970) (c:=970) case28x42x970_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 43 (28*43-(L 28 43+9))=996 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x43x996) (c:=996) case28x43x996_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 43 (28*43-(L 28 43+10))=982 by decide +kernel] at eq
    subst c
    exact exact28x43x982 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 44 (28*44-(L 28 44+9))=1021 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x44x1021) (c:=1021) case28x44x1021_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 44 (28*44-(L 28 44+10))=1008 by decide +kernel] at eq
    subst c
    exact (col colour28x44x1008).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 28 45 (28*45-(L 28 45+10))=1033 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case28x45x1033) (c:=1033) case28x45x1033_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim

#print axioms row28
end
end RectangularH3.U2Jan
