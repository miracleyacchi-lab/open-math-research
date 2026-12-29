import Point824
import Block8230
import Block8231
import Block8232
import Block8233
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 165000
variable {a b c l e h : ℕ}

theorem page825 (ha:48≤a) (al:a≤108) (lp:200≤l) (lt:l≤215) : Mini.row822 a l=true := by
  have all (i:ℕ) (k:i<4) : Mini.piece822 i=true := by
    interval_cases i
    · exact Mini.b8230
    · exact Mini.b8231
    · exact Mini.b8232
    exact Mini.b8233
  have ok:=all ((l-200)/4) (by omega)
  unfold Mini.piece822 at ok
  have s:=List.all_eq_true.mp ok ((l-200)%4) (List.mem_range.mpr (by omega))
  rw [show 200+4*((l-200)/4)+(l-200)%4=l by omega] at s
  unfold Mini.page822 at s
  have u:=List.all_eq_true.mp s (a-48) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel ha] at u

theorem rows825 (T:Table809 a b c l e 17) (w:Within 15 17 a b l e h)
    (ha:a≤108) (hb:b≤169) (lp:200≤l) (lt:l≤215)
    (fl:Mini.start822 a b l≤h) (hh:h≤2*l+72)
    (bad:¬GridSpan a b c (expected a b c)) : Windows.funded a b e 17 := by
  have ok:=page825 T.ha ha lp lt
  have ll:=w.ll
  have ab:=T.ab
  simp only [Mini.row822,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,show l+2-a=b by omega] at ok
  obtain ⟨⟨cash,first⟩,second⟩:=ok.resolve_left (by omega)
  have eq:=w.eq
  have dj:17+1≤(e+17)/b+1:=by
    have y:17≤(e+17)/b:=(Nat.le_div_iff_mul_le (by have:=T.ha;omega:0<b)).mpr (by omega)
    omega
  rcases lt_or_ge h (Mini.missing822 a b).1 with k|k
  · rw [walk815] at first
    exact walk810 T w fl (le_min hh (by omega)) dj bad 8 first
  rcases le_or_gt h (Mini.missing822 a b).2 with g|g
  · exact (bad (price824 T eq hh lt k g)).elim
  have use:=second.resolve_left (by omega)
  rw [walk815] at use
  exact walk810 T w g hh dj bad 8 use
#print axioms rows825
end RectangularH3.Upper.Ridge.Fine
