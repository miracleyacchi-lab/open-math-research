import U2Num36
import U2Bin36x37x1111
import U2Bin36x37x1096
import U2Bin36x38x1129
import U2Bin36x39x1161
import U2Bin36x47x1425
import U2Bin36x48x1458
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

open Binary

theorem row36:Reached 36:=by
  intro i b c st g cap edge _ _ _ _ _ _ _ _ _ _ col bad _
  have ha:i=36:=g.1.2
  subst i
  rcases below158 st g.1.1 (by decide) g.2 cap edge with grid|⟨h,hb⟩
  · exact grid
  rcases select160 st h hb g.2 cap run36 with grid|found
  · exact grid
  have left:=of_decide_eq_true found
  rcases left with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 36 36 (36*36-(L 36 36+10))=1064 by decide +kernel] at eq
    subst c
    exact (col colour36x36x1064).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 36 37 (36*37-(L 36 37+9))=1111 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case36x37x1111) (c:=1111) case36x37x1111_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 36 37 (36*37-(L 36 37+10))=1096 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case36x37x1096) (c:=1096) case36x37x1096_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 36 38 (36*38-(L 36 38+10))=1129 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case36x38x1129) (c:=1129) case36x38x1129_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 36 39 (36*39-(L 36 39+10))=1161 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case36x39x1161) (c:=1161) case36x39x1161_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 36 45 (36*45-(L 36 45+10))=1358 by decide +kernel] at eq
    subst c
    exact exact36x45x1358 st
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 36 46 (36*46-(L 36 46+10))=1392 by decide +kernel] at eq
    subst c
    exact (col colour36x46x1392).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 36 47 (36*47-(L 36 47+10))=1425 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case36x47x1425) (c:=1425) case36x47x1425_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim
  · have eq:=rank158 st h g.2 hd
    rw [show smallRankHigh0225 36 48 (36*48-(L 36 48+10))=1458 by decide +kernel] at eq
    subst c
    exact (bad (Raw.hit156 (D:=case36x48x1458) (c:=1458) case36x48x1458_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).elim

#print axioms row36
end
end RectangularH3.U2Jan
