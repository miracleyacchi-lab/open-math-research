import Page783
import Root782
namespace RectangularH3.Upper.Ridge.Fine
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 135000
variable {s j a A b B x y l e h d F H m v p u T W : ℕ}

theorem gate785 (w:Within s j x y l e h) (fl:floor783 s j≤l)
    (xa:a≤x) (ax:x≤A) (yb:b≤y) (by':y≤B) (bp:2≤b)
    (ok:gate783 s j a A b B=true) : Windows.funded x y e j := by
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
  simp only [gate783,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ha,one⟩,two⟩:=ok.resolve_left (by omega)
  rcases le_or_gt ((e+j)/y+1) j with hd|hd
  · exact short776 hj ha xa xy yb by' (by omega) eq ll high1 rfl hd one
  exact split777 record 4 ha xa ax yb by' bp low1 high1 rfl hd two

theorem search785 (w:Within s j x y l e h) (fl:floor783 s j≤l) (t:ℕ)
    (xa:a≤x) (ax:x≤A) (yb:b≤y) (by':y≤B) (bp:2≤b)
    (ok:search783 t s j a A b B=true) : Windows.funded x y e j := by
  induction t generalizing a A b B with
  | zero => exact gate785 w fl xa ax yb by' bp ok
  | succ t ih =>
    rw [search783,Bool.or_eq_true] at ok
    rcases ok with h|h
    · exact gate785 w fl xa ax yb by' bp h
    split at h
    · rw [Bool.and_eq_true] at h
      rcases le_or_gt x ((a+A)/2) with u|u
      · exact ih xa u yb by' bp h.1
      exact ih u ax yb by' bp h.2
    rw [Bool.and_eq_true] at h
    rcases le_or_gt y ((b+B)/2) with u|u
    · exact ih xa ax yb u bp h.1
    exact ih xa ax u by' (by omega) h.2

theorem use785 (w:Within s j x y l e h) (fl:floor783 s j≤l)
    (hs:19≤s) (ht:s≤21) (fit:3*s<x) (cap:y<cut s) (hj:j=s+2 ∨ j=s+3) : Windows.funded x y e j := by
  have z:page783 s=true:=by
    obtain ⟨o,t,k⟩:=checked783
    interval_cases s
    · exact o
    · exact t
    exact k
  unfold page783 at z
  dsimp only at z
  rw [Bool.and_eq_true] at z
  have all:search783 36 s j (3*s+1) (cut s-1) (3*s+1) (cut s-1)=true:=by
    rcases hj with rfl|rfl
    · exact z.1
    exact z.2
  have xy:=w.xy
  exact search785 w fl 36 fit (by omega) (by omega) (by omega) (by omega) all
#print axioms use785
end RectangularH3.Upper.Ridge.Fine
