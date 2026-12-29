import Next839
import Root828
import ShiftGrid
import Band832
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 165000
variable {a b c l e j h F H s:ℕ}

theorem long841 (T:Table809 a b c l e j) (reg:3*l≤2*c) (p:Mini.Next.pay a b l e=true) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨ha,ab,edge,big,_,_,ll,ee,top,_,_⟩:=T
  have eq:expected a b c+e=a*b:=by unfold deficit at ee;omega
  have y:a*b-e=expected a b c:=by omega
  unfold Mini.Next.pay at p
  dsimp only at p
  rw [y,←top] at p
  rw [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at p
  rcases p with (p|⟨h,k⟩)|⟨i,_,ok⟩
  · have z:=(rawVolume (by omega) ab (show L a b≤c by omega)).2
    rw [ll] at z
    nlinarith only [z,p,congrArg (fun t=>t*(l+c)) eq]
  · apply gridAt ha ab _ (show 3≤13 by decide) h
    · rw [ee,ll];exact k
    rw [ll];exact reg
  have u:=of_decide_eq_true ok
  exact ShiftRoute.grid (s:=i+1) u

theorem atom841 (T:Table809 a b c l e j) (w:Within s j a b l e h) (fl:F≤h) (hh:h≤H)
    (dj:j+1≤(e+j)/b+1) (bad:¬GridSpan a b c (expected a b c))
    (reg:3*l≤2*c) (ok:Mini.Next.atom a b l j F H=true) : Windows.funded a b e j := by
  rw [Mini.Next.atom,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,cell815] at ok
  rcases ok with ok|⟨eq,v⟩
  · exact cell810 T w fl hh dj bad ok
  rw [show j*l-H=e by have:=w.eq;omega] at v
  exact (bad (long841 T reg v)).elim

theorem walk841 (T:Table809 a b c l e j) (w:Within s j a b l e h) (fl:F≤h) (hh:h≤H)
    (dj:j+1≤(e+j)/b+1) (bad:¬GridSpan a b c (expected a b c)) (t:ℕ)
    (reg:3*l≤2*c) (ok:Mini.Next.walk t a b l j F H=true) : Windows.funded a b e j := by
  induction t generalizing F H with
  | zero => exact atom841 T w fl hh dj bad reg ok
  | succ t ih =>
    rw [Mini.Next.walk,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    rcases ok with o|⟨⟨_,o⟩,p⟩
    · exact atom841 T w fl hh dj bad reg o
    rcases le_or_gt h ((F+H)/2) with u|u
    · exact ih fl u o
    exact ih u hh p

#print axioms walk841
end RectangularH3.Upper.Ridge.Fine
