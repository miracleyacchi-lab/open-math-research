import Spend767
import Short765
import First763
import Rest764

namespace RectangularH3.Upper.Ridge.Windows
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 135000
variable {s j a A b B x y l e h d F H m v p u T W : ℕ}

structure Within (s j x y l e h : ℕ) : Prop where
  xy : x≤y
  sz : 10≤j
  wide : 3*s*(x-20)≤(x-3*s)*y+180
  miss : s*s≤l+3*s+12
  ll : l+2=x+y
  eq : e+h=j*l
  floor : low s j l≤h
  ceil : h≤high s j l

theorem pass768 (w:Within s j x y l e h)
    (xa:a≤x) (ax:x≤A) (yb:b≤y) (by':y≤B) (bp:2≤b)
    (ok:pass s j a A b B=true) : funded x y e j := by
  obtain ⟨xy,hj,wide,miss,ll,eq,lo,hi⟩:=w
  have low1:low s j (a+b-2)≤h:=by
    apply le_trans _ lo
    unfold low;split <;> omega
  have high1:h≤high s j (A+B-2):=by
    apply le_trans hi
    have div:l/(s-2)≤(A+B-2)/(s-2):=Nat.div_le_div_right (show l≤A+B-2 by omega)
    unfold high;split <;> omega
  have price:3*s*(a-20)≤(A-3*s)*B+180:=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right xa 20)).trans
      (wide.trans (Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le_sub_right ax _) by') le_rfl))
  simp only [pass,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ha,one⟩,two⟩:=ok.resolve_left (by omega)
  rcases le_or_gt ((e+j)/y+1) j with hd|hd
  · exact short765 hj ha xa xy yb by' (by omega) eq ll high1 rfl hd one
  exact full767 hj ha xa ax xy yb by' bp eq ll low1 high1 rfl hd two

theorem cover768 (w:Within s j x y l e h) (t:ℕ)
    (xa:a≤x) (ax:x≤A) (yb:b≤y) (by':y≤B) (bp:2≤b)
    (ok:cover t s j a A b B=true) : funded x y e j := by
  induction t generalizing a A b B with
  | zero => exact pass768 w xa ax yb by' bp ok
  | succ t ih =>
    rw [cover,Bool.or_eq_true] at ok
    rcases ok with h|h
    · exact pass768 w xa ax yb by' bp h
    split at h
    · rw [Bool.and_eq_true] at h
      rcases le_or_gt x ((a+A)/2) with u|u
      · exact ih xa u yb by' bp h.1
      exact ih u ax yb by' bp h.2
    rw [Bool.and_eq_true] at h
    rcases le_or_gt y ((b+B)/2) with u|u
    · exact ih xa ax yb u bp h.1
    exact ih xa ax u by' (by omega) h.2

theorem sheet768 (hs:23≤s) (top:s≤110) : sheet s=true := by
  rcases lt_or_ge s 28 with h|h
  · have z:=List.all_eq_true.mp first763 (s-23) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le hs] using z
  have z:=List.all_eq_true.mp rest764 (s-28) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le h] using z
#print axioms sheet768
#print axioms cover768
end RectangularH3.Upper.Ridge.Windows
