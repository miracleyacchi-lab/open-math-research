import BoxAStream1302
import Lean.Elab.Tactic.Omega
namespace RectangularH3.Backwards107

def boxAWindowLo1302 (a b : Nat) : Nat := a*b/2+1
def boxAWindowHi1302 (a b : Nat) : Nat := min 1344 (a*b-3*b)

/-- Stream the original packed code only through the provable rank window.
Every index removed from this computation is proved ineligible below. -/
def boxAWindowWidth1302 (a b code : Nat) : Bool :=
  boxAStream1302 a b (boxAWindowHi1302 a b-boxAWindowLo1302 a b)
    (boxAWindowLo1302 a b) (code >>> (4*boxAWindowLo1302 a b))

theorem boxA_eligible_in_window1302 {a b r : Nat}
    (h : boxANumEligible1302 a b r=true) :
    boxAWindowLo1302 a b≤r ∧ r<boxAWindowHi1302 a b := by
  have he : 0<r ∧ r<a*b ∧ r≤1343 ∧ boxANumLo1302 a b r≤boxANumHi1302 a b r ∧
      a+b-2+5≤boxANumHi1302 a b r ∧ 3*b<a*b-r := of_decide_eq_true h
  obtain ⟨_,hr,hmax,_,hlo,hdef⟩ := he
  have hE : 0<a*b-r := by omega
  have hdiv : a+b-2+5≤r*(a+b-2)/(a*b-r) :=
    Nat.le_trans hlo (Nat.min_le_right _ _)
  have hm := (Nat.le_div_iff_mul_le hE).mp hdiv
  have hgt : a*b-r<r := by
    by_cases hlt : a*b-r<r
    · exact hlt
    have hnot := hlt
    have hle : r≤a*b-r := Nat.le_of_not_gt hnot
    have hmul := Nat.mul_le_mul_right (a+b-2) hle
    rw [Nat.mul_comm (a*b-r) (a+b-2)] at hmul
    rw [Nat.add_mul] at hm
    omega
  constructor
  · unfold boxAWindowLo1302; omega
  · unfold boxAWindowHi1302
    exact Nat.lt_min.mpr ⟨by omega,by omega⟩

/-- Exact old full-range check from the smaller completed window check.
No omitted index is presumed valid: it is outside the eligible window. -/
theorem boxAWindow_implies_num1302 {a b code : Nat}
    (h : boxAWindowWidth1302 a b code=true) :
    boxANumWidth1302 a b code=true := by
  unfold boxAWindowWidth1302 at h
  rw [boxAStream_range_eq1302] at h
  unfold boxANumWidth1302
  apply List.all_eq_true.mpr
  intro r _
  by_cases he : boxANumEligible1302 a b r=true
  · obtain ⟨hlo,hhi⟩ := boxA_eligible_in_window1302 he
    have hm : r∈List.range' (boxAWindowLo1302 a b)
        (boxAWindowHi1302 a b-boxAWindowLo1302 a b) := by
      rw [List.mem_range'_1]
      omega
    exact List.all_eq_true.mp h r hm
  · have hf : boxANumEligible1302 a b r=false := by
      cases hE : boxANumEligible1302 a b r <;> simp_all
    simp [hf]

#print axioms boxA_eligible_in_window1302
#print axioms boxAWindow_implies_num1302
end RectangularH3.Backwards107
