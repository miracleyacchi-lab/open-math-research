import Bridge815
import Pocket822
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 155000
variable {a b c l e h : ℕ}

theorem spot824 : GridSpan 89 114 480 (expected 89 114 480) := by
  refine Broad331.solvedGrid (by decide) (by decide) (by decide) (.inr (.inr (.inr (.inr ?_))))
  decide +kernel

theorem price824 (T:Table809 a b c l e 17) (eq:e+h=17*l)
    (sh:h≤2*l+72) (lim:l≤215) (low:(Mini.missing822 a b).1≤h) (hi:h≤(Mini.missing822 a b).2) :
    GridSpan a b c (expected a b c) := by
  have ll:l+2=a+b:=by have z:=T.ll;have:=T.ha;have:=T.ab;unfold L at z;omega
  have z:=T.ee
  have bb:=T.big
  have y:a*b-e=expected a b c:=by unfold deficit at z;omega
  have top:c=(a*b-e)*l/e:=by rw [y];exact T.top
  unfold Mini.missing822 at low hi
  by_cases f:a=87 ∧ b=115
  · rw [if_pos f] at low hi
    obtain ⟨rfl,rfl⟩:=f
    have el:l=200:=by omega
    subst l
    have small:2979≤e:=by omega
    have large:e≤2981:=by omega
    have ec:c=471:=by interval_cases e <;> exact top
    clear top
    subst c
    have val:deficit 87 115 471=2982:=by decide +kernel
    omega
  rw [if_neg f] at low hi
  by_cases g:a=88 ∧ b=114
  · rw [if_pos g] at low hi
    obtain ⟨rfl,rfl⟩:=g
    have el:l=200:=by omega
    have ee:e=2979:=by omega
    rw [el,ee] at top
    have ec:c=473:=top
    clear top
    subst c
    have val:deficit 88 114 473=2981:=by decide +kernel
    rw [ee] at z
    omega
  rw [if_neg g] at low hi
  by_cases k:a=89 ∧ b=114
  · rw [if_pos k] at low hi
    obtain ⟨rfl,rfl⟩:=k
    have el:l=201:=by omega
    have ee:e=2994:=by omega
    rw [el,ee] at top
    have ec:c=480:=top
    clear top
    subst c
    exact spot824
  rw [if_neg k] at low
  change 1000≤h at low
  omega
#print axioms spot824
#print axioms price824
end RectangularH3.Upper.Ridge.Fine
