import U2Num26
import U2Bin26x26x522
import U2Bin26x27x545
import U2Bin26x27x535
import U2Bin26x28x568
import U2Bin26x28x558
import U2Bin26x29x591
import U2Bin26x29x581
import U2Bin26x30x604
import U2Bin26x30x594
import U2Bin26x31x648
import U2Bin26x31x637
import U2Bin26x31x627
import U2Bin26x32x660
import U2Bin26x33x684
import U2Bin26x34x707
import U2Bin26x35x730
import U2Bin26x35x719
import U2Bin26x36x753
import U2Bin26x37x777
import U2Bin26x37x765
import U2Bin26x38x800
import U2Bin26x38x788
import U2Bin26x39x812
import U2Bin26x40x847
import U2Bin26x40x835
import U2Bin26x41x871
import U2Bin26x41x858
import U2Bin26x41x846
import U2Bin26x42x894
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row26:Reached 26:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=26:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run26 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 26 (26*26-(L 26 26+9))=522 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x26x522) (c:=522) case26x26x522_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 26 (26*26-(L 26 26+10))=513 by decide +kernel] at eq
    subst c
    exact (col colour26x26x513).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 27 (26*27-(L 26 27+9))=545 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x27x545) (c:=545) case26x27x545_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 27 (26*27-(L 26 27+10))=535 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x27x535) (c:=535) case26x27x535_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 28 (26*28-(L 26 28+9))=568 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x28x568) (c:=568) case26x28x568_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 28 (26*28-(L 26 28+10))=558 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x28x558) (c:=558) case26x28x558_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 29 (26*29-(L 26 29+9))=591 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x29x591) (c:=591) case26x29x591_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 29 (26*29-(L 26 29+10))=581 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x29x581) (c:=581) case26x29x581_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 29 (26*29-(L 26 29+11))=571 by decide +kernel] at eq
    subst c
    exact exact26x29x571 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 30 (26*30-(L 26 30+9))=614 by decide +kernel] at eq
    subst c
    exact (col colour26x30x614).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 30 (26*30-(L 26 30+10))=604 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x30x604) (c:=604) case26x30x604_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 30 (26*30-(L 26 30+11))=594 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x30x594) (c:=594) case26x30x594_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 31 (26*31-(L 26 31+8))=648 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x31x648) (c:=648) case26x31x648_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 31 (26*31-(L 26 31+9))=637 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x31x637) (c:=637) case26x31x637_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 31 (26*31-(L 26 31+10))=627 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x31x627) (c:=627) case26x31x627_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 32 (26*32-(L 26 32+9))=660 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x32x660) (c:=660) case26x32x660_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 33 (26*33-(L 26 33+9))=684 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x33x684) (c:=684) case26x33x684_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 34 (26*34-(L 26 34+9))=707 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x34x707) (c:=707) case26x34x707_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 35 (26*35-(L 26 35+9))=730 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x35x730) (c:=730) case26x35x730_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 35 (26*35-(L 26 35+10))=719 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x35x719) (c:=719) case26x35x719_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 36 (26*36-(L 26 36+9))=753 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x36x753) (c:=753) case26x36x753_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 36 (26*36-(L 26 36+10))=742 by decide +kernel] at eq
    subst c
    exact (col colour26x36x742).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 37 (26*37-(L 26 37+9))=777 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x37x777) (c:=777) case26x37x777_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 37 (26*37-(L 26 37+10))=765 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x37x765) (c:=765) case26x37x765_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 38 (26*38-(L 26 38+9))=800 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x38x800) (c:=800) case26x38x800_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 38 (26*38-(L 26 38+10))=788 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x38x788) (c:=788) case26x38x788_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 39 (26*39-(L 26 39+9))=824 by decide +kernel] at eq
    subst c
    exact (col colour26x39x824).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 39 (26*39-(L 26 39+10))=812 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x39x812) (c:=812) case26x39x812_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 40 (26*40-(L 26 40+9))=847 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x40x847) (c:=847) case26x40x847_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 40 (26*40-(L 26 40+10))=835 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x40x835) (c:=835) case26x40x835_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 41 (26*41-(L 26 41+9))=871 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x41x871) (c:=871) case26x41x871_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 41 (26*41-(L 26 41+10))=858 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x41x858) (c:=858) case26x41x858_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 41 (26*41-(L 26 41+11))=846 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x41x846) (c:=846) case26x41x846_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 26 42 (26*42-(L 26 42+9))=894 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case26x42x894) (c:=894) case26x42x894_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim

#print axioms row26
end
end RectangularH3.U2Jan
