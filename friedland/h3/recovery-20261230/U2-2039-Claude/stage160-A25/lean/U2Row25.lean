import U2Num25
import U2Bin25x25x478
import U2Bin25x26x500
import U2Bin25x26x490
import U2Bin25x27x522
import U2Bin25x28x544
import U2Bin25x28x534
import U2Bin25x29x566
import U2Bin25x29x556
import U2Bin25x30x588
import U2Bin25x30x577
import U2Bin25x30x568
import U2Bin25x31x599
import U2Bin25x31x589
import U2Bin25x32x643
import U2Bin25x32x632
import U2Bin25x32x621
import U2Bin25x33x654
import U2Bin25x34x677
import U2Bin25x35x699
import U2Bin25x36x721
import U2Bin25x36x710
import U2Bin25x37x744
import U2Bin25x38x766
import U2Bin25x38x755
import U2Bin25x39x789
import U2Bin25x39x777
import U2Bin25x40x800
import U2Bin25x41x834
import U2Bin25x41x822
import U2Bin25x42x833
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row25:Reached 25:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=25:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run25 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 25 (25*25-(L 25 25+9))=478 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x25x478) (c:=478) case25x25x478_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 25 (25*25-(L 25 25+10))=469 by decide +kernel] at eq
    subst c
    exact exact25x25x469 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 26 (25*26-(L 25 26+9))=500 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x26x500) (c:=500) case25x26x500_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 26 (25*26-(L 25 26+10))=490 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x26x490) (c:=490) case25x26x490_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 27 (25*27-(L 25 27+9))=522 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x27x522) (c:=522) case25x27x522_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 27 (25*27-(L 25 27+10))=512 by decide +kernel] at eq
    subst c
    exact (col colour25x27x512).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 28 (25*28-(L 25 28+9))=544 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x28x544) (c:=544) case25x28x544_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 28 (25*28-(L 25 28+10))=534 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x28x534) (c:=534) case25x28x534_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 29 (25*29-(L 25 29+9))=566 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x29x566) (c:=566) case25x29x566_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 29 (25*29-(L 25 29+10))=556 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x29x556) (c:=556) case25x29x556_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 30 (25*30-(L 25 30+9))=588 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x30x588) (c:=588) case25x30x588_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 30 (25*30-(L 25 30+10))=577 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x30x577) (c:=577) case25x30x577_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 30 (25*30-(L 25 30+11))=568 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x30x568) (c:=568) case25x30x568_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 31 (25*31-(L 25 31+9))=610 by decide +kernel] at eq
    subst c
    exact (col colour25x31x610).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 31 (25*31-(L 25 31+10))=599 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x31x599) (c:=599) case25x31x599_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 31 (25*31-(L 25 31+11))=589 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x31x589) (c:=589) case25x31x589_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 32 (25*32-(L 25 32+8))=643 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x32x643) (c:=643) case25x32x643_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 32 (25*32-(L 25 32+9))=632 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x32x632) (c:=632) case25x32x632_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 32 (25*32-(L 25 32+10))=621 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x32x621) (c:=621) case25x32x621_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 33 (25*33-(L 25 33+9))=654 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x33x654) (c:=654) case25x33x654_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 34 (25*34-(L 25 34+9))=677 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x34x677) (c:=677) case25x34x677_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 35 (25*35-(L 25 35+9))=699 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x35x699) (c:=699) case25x35x699_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 36 (25*36-(L 25 36+9))=721 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x36x721) (c:=721) case25x36x721_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 36 (25*36-(L 25 36+10))=710 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x36x710) (c:=710) case25x36x710_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 37 (25*37-(L 25 37+9))=744 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x37x744) (c:=744) case25x37x744_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 37 (25*37-(L 25 37+10))=732 by decide +kernel] at eq
    subst c
    exact (col colour25x37x732).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 38 (25*38-(L 25 38+9))=766 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x38x766) (c:=766) case25x38x766_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 38 (25*38-(L 25 38+10))=755 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x38x755) (c:=755) case25x38x755_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 39 (25*39-(L 25 39+9))=789 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x39x789) (c:=789) case25x39x789_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 39 (25*39-(L 25 39+10))=777 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x39x777) (c:=777) case25x39x777_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 40 (25*40-(L 25 40+9))=812 by decide +kernel] at eq
    subst c
    exact (col colour25x40x812).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 40 (25*40-(L 25 40+10))=800 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x40x800) (c:=800) case25x40x800_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 41 (25*41-(L 25 41+9))=834 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x41x834) (c:=834) case25x41x834_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 41 (25*41-(L 25 41+10))=822 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x41x822) (c:=822) case25x41x822_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 25 42 (25*42-(L 25 42+11))=833 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case25x42x833) (c:=833) case25x42x833_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim

#print axioms row25
end
end RectangularH3.U2Jan
