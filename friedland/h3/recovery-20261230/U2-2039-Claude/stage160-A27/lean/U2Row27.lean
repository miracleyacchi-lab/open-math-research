import U2Num27
import U2Bin27x27x569
import U2Bin27x27x559
import U2Bin27x28x593
import U2Bin27x28x583
import U2Bin27x28x573
import U2Bin27x29x606
import U2Bin27x29x596
import U2Bin27x30x652
import U2Bin27x30x641
import U2Bin27x30x630
import U2Bin27x31x665
import U2Bin27x32x689
import U2Bin27x33x713
import U2Bin27x34x737
import U2Bin27x35x761
import U2Bin27x36x786
import U2Bin27x36x774
import U2Bin27x37x810
import U2Bin27x37x798
import U2Bin27x38x822
import U2Bin27x39x859
import U2Bin27x39x846
import U2Bin27x40x883
import U2Bin27x41x908
import U2Bin27x42x932
import U2Bin27x43x957
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row27:Reached 27:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=27:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run27 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 27 (27*27-(L 27 27+9))=569 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x27x569) (c:=569) case27x27x569_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 27 (27*27-(L 27 27+10))=559 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x27x559) (c:=559) case27x27x559_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 28 (27*28-(L 27 28+9))=593 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x28x593) (c:=593) case27x28x593_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 28 (27*28-(L 27 28+10))=583 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x28x583) (c:=583) case27x28x583_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 28 (27*28-(L 27 28+11))=573 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x28x573) (c:=573) case27x28x573_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 29 (27*29-(L 27 29+9))=617 by decide +kernel] at eq
    subst c
    exact (col colour27x29x617).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 29 (27*29-(L 27 29+10))=606 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x29x606) (c:=606) case27x29x606_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 29 (27*29-(L 27 29+11))=596 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x29x596) (c:=596) case27x29x596_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 30 (27*30-(L 27 30+8))=652 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x30x652) (c:=652) case27x30x652_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 30 (27*30-(L 27 30+9))=641 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x30x641) (c:=641) case27x30x641_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 30 (27*30-(L 27 30+10))=630 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x30x630) (c:=630) case27x30x630_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 31 (27*31-(L 27 31+9))=665 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x31x665) (c:=665) case27x31x665_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 32 (27*32-(L 27 32+9))=689 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x32x689) (c:=689) case27x32x689_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 33 (27*33-(L 27 33+9))=713 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x33x713) (c:=713) case27x33x713_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 34 (27*34-(L 27 34+9))=737 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x34x737) (c:=737) case27x34x737_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 34 (27*34-(L 27 34+10))=725 by decide +kernel] at eq
    subst c
    exact exact27x34x725 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 35 (27*35-(L 27 35+9))=761 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x35x761) (c:=761) case27x35x761_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 35 (27*35-(L 27 35+10))=750 by decide +kernel] at eq
    subst c
    exact (col colour27x35x750).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 36 (27*36-(L 27 36+9))=786 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x36x786) (c:=786) case27x36x786_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 36 (27*36-(L 27 36+10))=774 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x36x774) (c:=774) case27x36x774_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 37 (27*37-(L 27 37+9))=810 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x37x810) (c:=810) case27x37x810_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 37 (27*37-(L 27 37+10))=798 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x37x798) (c:=798) case27x37x798_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 38 (27*38-(L 27 38+9))=834 by decide +kernel] at eq
    subst c
    exact (col colour27x38x834).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 38 (27*38-(L 27 38+10))=822 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x38x822) (c:=822) case27x38x822_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 39 (27*39-(L 27 39+9))=859 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x39x859) (c:=859) case27x39x859_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 39 (27*39-(L 27 39+10))=846 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x39x846) (c:=846) case27x39x846_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 40 (27*40-(L 27 40+9))=883 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x40x883) (c:=883) case27x40x883_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 41 (27*41-(L 27 41+9))=908 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x41x908) (c:=908) case27x41x908_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 42 (27*42-(L 27 42+9))=932 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x42x932) (c:=932) case27x42x932_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 43 (27*43-(L 27 43+9))=957 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case27x43x957) (c:=957) case27x43x957_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 27 44 (27*44-(L 27 44+10))=968 by decide +kernel] at eq
    subst c
    exact exact27x44x968 st

#print axioms row27
end
end RectangularH3.U2Jan
