import Walk810
import Score808
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 165000
variable {s j a A b B x y l e h c : ℕ}
theorem gate811 (w:Within s j x y l e h) (fl:floor783 s j≤l) (lp:216≤l) (T:Table809 x y c l e j)
    (cut:(j+1)*(j+2)+l/(s-2)+1≤h) (bad:¬GridSpan x y c (expected x y c))
    (xa:a≤x) (ax:x≤A) (yb:b≤y) (by':y≤B) (bp:2≤b)
    (ok:gate807 s j a A b B=true) : Windows.funded x y e j := by
  have record:=w
  obtain ⟨xy,hj,wide,miss,ll,eq,lo,hi⟩:=w
  have low1:low s j (a+b-2)≤h:=by
    apply le_trans _ lo
    unfold low;split <;> omega
  have high1:h≤high s j (A+B-2):=by
    apply le_trans hi
    have div:l/(s-2)≤(A+B-2)/(s-2):=Nat.div_le_div_right (show l≤A+B-2 by omega)
    unfold high;split <;> omega
  have price:3*s*(a-20)≤(A-3*s)*B+216:=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right xa 20)).trans
      (wide.trans (Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le_sub_right ax _) by') le_rfl))
  simp only [gate807,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ha,one⟩,two⟩:=ok.resolve_left (by omega)
  rcases le_or_gt ((e+j)/y+1) j with hd|hd
  · exact short776 hj ha xa xy yb by' (by omega) eq ll high1 rfl hd one
  rcases two with two|⟨⟨rfl,rfl⟩,two⟩
  · exact split796 record 4 ha xa ax yb by' bp low1 high1 rfl hd two
  obtain rfl : a=x:=by omega
  obtain rfl : b=y:=by omega
  rw [show a+b-2=l by omega] at two low1 high1
  exact walk810 T record (max_le low1 cut) high1 hd bad 11 two

theorem search811 (w:Within s j x y l e h) (fl:floor783 s j≤l) (lp:216≤l) (T:Table809 x y c l e j)
    (cut:(j+1)*(j+2)+l/(s-2)+1≤h) (bad:¬GridSpan x y c (expected x y c)) (t:ℕ)
    (xa:a≤x) (ax:x≤A) (yb:b≤y) (by':y≤B) (bp:2≤b)
    (ok:search807 t s j a A b B=true) : Windows.funded x y e j := by
  induction t generalizing a A b B with
  | zero => exact gate811 w fl lp T cut bad xa ax yb by' bp ok
  | succ t ih =>
    rw [search807,Bool.or_eq_true] at ok
    rcases ok with h|h
    · exact gate811 w fl lp T cut bad xa ax yb by' bp h
    split at h
    · rw [Bool.and_eq_true] at h
      rcases le_or_gt x ((a+A)/2) with u|u
      · exact ih xa u yb by' bp h.1
      exact ih u ax yb by' bp h.2
    rw [Bool.and_eq_true] at h
    rcases le_or_gt y ((b+B)/2) with u|u
    · exact ih xa ax yb u bp h.1
    exact ih xa ax u by' (by omega) h.2

theorem use811 (w:Within s j x y l e h) (fl:floor783 s j≤l) (lp:216≤l) (T:Table809 x y c l e j)
    (cut:(j+1)*(j+2)+l/(s-2)+1≤h) (bad:¬GridSpan x y c (expected x y c))
    (hs:16≤s) (ht:s≤17) (_ha:48≤x) (fit:3*s<x) (cap:y<Fine.cut s) (hj:j=s+2 ∨ j=s+3) : Windows.funded x y e j := by
  have z:book807 s=true:=by
    rcases (by omega:s=17 ∨ s=16) with rfl|rfl
    · exact score808.1
    exact score808.2
  have ab:=w.xy
  have lo:max 48 (3*s+1)≤x:=by omega
  simp only [book807,Bool.and_eq_true] at z
  rcases hj with rfl|rfl
  · exact search811 w fl lp T cut bad 36 lo (by omega) (by omega) (by omega) (by omega) z.1
  exact search811 w fl lp T cut bad 36 lo (by omega) (by omega) (by omega) (by omega) z.2
#print axioms use811
end RectangularH3.Upper.Ridge.Fine
