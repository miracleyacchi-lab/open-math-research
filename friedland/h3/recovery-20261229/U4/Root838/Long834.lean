import Root828
import ShiftGrid
import Band832
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 165000
variable {a b c l e j h F H s:ℕ}

theorem long834 (T:Table809 a b c l e j) (p:Mini.Band.pay a b l e) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨ha,ab,edge,big,_,_,ll,ee,top,_,_⟩:=T
  have eq:expected a b c+e=a*b:=by unfold deficit at ee;omega
  have y:a*b-e=expected a b c:=by omega
  unfold Mini.Band.pay at p
  dsimp only at p
  rw [y,←top] at p
  rcases p with p|p|p
  · have z:=(rawVolume (by omega) ab (show L a b≤c by omega)).2
    rw [ll] at z
    nlinarith only [z,p,congrArg (fun t=>t*(l+c)) eq]
  · exact ShiftRoute.grid (s:=1) p
  exact ShiftRoute.grid (s:=2) p

theorem atom834 (T:Table809 a b c l e j) (w:Within s j a b l e h) (fl:F≤h) (hh:h≤H)
    (dj:j+1≤(e+j)/b+1) (bad:¬GridSpan a b c (expected a b c))
    (ok:Mini.Band.atom a b l j F H=true) : Windows.funded a b e j := by
  rw [Mini.Band.atom,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,cell815] at ok
  rcases ok with ok|⟨eq,v⟩
  · exact cell810 T w fl hh dj bad ok
  rw [show j*l-H=e by have:=w.eq;omega] at v
  exact (bad (long834 T v)).elim

theorem walk834 (T:Table809 a b c l e j) (w:Within s j a b l e h) (fl:F≤h) (hh:h≤H)
    (dj:j+1≤(e+j)/b+1) (bad:¬GridSpan a b c (expected a b c)) (t:ℕ)
    (ok:Mini.Band.walk t a b l j F H=true) : Windows.funded a b e j := by
  induction t generalizing F H with
  | zero => exact atom834 T w fl hh dj bad ok
  | succ t ih =>
    rw [Mini.Band.walk,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    rcases ok with o|⟨⟨_,o⟩,p⟩
    · exact atom834 T w fl hh dj bad o
    rcases le_or_gt h ((F+H)/2) with u|u
    · exact ih fl u o
    exact ih u hh p

theorem format8788 : GridSpan 87 88 374 (expected 87 88 374) :=
  ShiftRoute.grid (s:=2) (by decide +kernel)
#print axioms ShiftRoute.grid
#print axioms format8788
#print axioms walk834
end RectangularH3.Upper.Ridge.Fine
