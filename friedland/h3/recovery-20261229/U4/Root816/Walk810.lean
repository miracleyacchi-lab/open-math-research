import Endpoint809
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange Windows
set_option Elab.async false
set_option maxHeartbeats 17500000
set_option maxRecDepth 165000
variable {a b c s l e j h F H : ℕ}

theorem rescue810 (T:Table809 a b c l e j) (w:Within s j a b l e h) (fl:F≤h) (hh:h≤H)
    (ok:rescue807 a b l j F H=true) : GridSpan a b c (expected a b c) := by
  simp only [rescue807,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨lf,dj⟩,full⟩,last⟩:=ok
  have eq:=w.eq
  have ha:=T.ha
  have ab:=T.ab
  have ka:=T.strict
  have hj:=T.index
  have minj:j-1≤(e+(j-1))/b := (Nat.le_div_iff_mul_le (by omega:0<b)).mpr (by omega)
  have q:e+(h-l)=(j-1)*l:=by rw [Nat.sub_mul,one_mul];omega
  rw [show a-j=a-(j-1+1) by omega] at full
  have fit:=full795 (by omega:10≤j-1) (by omega:3*(j-1-2)<a) le_rfl le_rfl ab
    le_rfl le_rfl (by omega) q w.ll (Nat.sub_le_sub_right fl l) (Nat.sub_le_sub_right hh l)
    rfl (by omega) full
  exact last809 T (by omega) (by omega) fit last

theorem cell810 (T:Table809 a b c l e j) (w:Within s j a b l e h) (fl:F≤h) (hh:h≤H)
    (dj:j+1≤(e+j)/b+1) (bad:¬GridSpan a b c (expected a b c))
    (ok:cell807 a b l j F H=true) : funded a b e j := by
  simp only [cell807,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ((u|u)|u)|⟨u,v⟩
  · omega
  · exact full795 w.sz T.strict le_rfl le_rfl w.xy le_rfl le_rfl (by have:=w.xy;have:=T.ha;omega)
      w.eq w.ll fl hh rfl dj u
  · exact (bad (rescue810 T w fl hh u)).elim
  rw [show j*l-F=e by have:=w.eq;omega] at v
  exact spend654 v

theorem walk810 (T:Table809 a b c l e j) (w:Within s j a b l e h) (fl:F≤h) (hh:h≤H)
    (dj:j+1≤(e+j)/b+1) (bad:¬GridSpan a b c (expected a b c)) (t:ℕ)
    (ok:walk807 t a b l j F H=true) : funded a b e j := by
  induction t generalizing F H with
  | zero => exact cell810 T w fl hh dj bad ok
  | succ t ih =>
    rw [walk807,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    rcases ok with o|⟨⟨_,o⟩,p⟩
    · exact cell810 T w fl hh dj bad o
    rcases le_or_gt h ((F+H)/2) with u|u
    · exact ih fl u o
    exact ih u hh p
#print axioms walk810
end RectangularH3.Upper.Ridge.Fine
