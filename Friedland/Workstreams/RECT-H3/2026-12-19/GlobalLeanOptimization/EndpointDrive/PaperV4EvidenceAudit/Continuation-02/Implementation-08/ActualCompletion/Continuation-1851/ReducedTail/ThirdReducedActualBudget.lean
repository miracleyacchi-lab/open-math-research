import ThirdReducedSingleCentre
import Target
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Ring

namespace RectangularH3.LowDeficit.ThirdReducedTail
open scoped Nat

/-- The precise critical surplus upper bound, without a Nat subtraction
in either side. This is the missing arithmetic input to the reduced tail
numerator lemma, not the actual single-centre geometry. -/
theorem expected_remainder_strict {a b c : ℕ} (hs : Strict a b c) :
    expected a b c * L a b <
      c * deficit a b c + L a b + c := by
  let d := L a b+c
  let R := expected a b c
  have ha := hs.first
  have heb := hs.ordered₁
  have hbc := hs.ordered₂
  have hL : L a b = a+b-2 := rfl
  have hd : 0 < d := by dsimp [d]; omega
  have he : R=(a*b*c ⌈/⌉ d) := by
    unfold R expected
    congr 1
    dsimp [d]
    omega
  have hc : 0 < a*b*c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hr : 0 < R := by
    by_contra! h
    have h0 : R ≤ 0 := by omega
    rw [he, _root_.ceilDiv_le_iff_le_mul hd] at h0
    simp at h0
    omega
  have hRab : R ≤ a*b := by
    rw [he, _root_.ceilDiv_le_iff_le_mul hd]
    rw [Nat.mul_comm d]
    exact Nat.mul_le_mul_left _ (by dsimp [d]; omega)
  have hrlt : d*(R-1)<a*b*c := by
    by_contra! hh
    have hhR : R ≤ R-1 := by
      calc
        R = (a*b*c ⌈/⌉ d) := he
        _ ≤ R-1 := (_root_.ceilDiv_le_iff_le_mul hd).2 hh
    omega
  have hfold : d*R = d*(R-1)+d := by
    have hh : R=R-1+1 := by omega
    calc
      d*R = d*(R-1+1) := congrArg (d*·) hh
      _ = d*(R-1)+d := by ring
  have hbd : d*R<a*b*c+d := by omega
  have hEval : deficit a b c = a*b-R := rfl
  have hsum : deficit a b c+R=a*b := by omega
  have hprod : c*deficit a b c+c*R=a*b*c := calc
    _ = c*(deficit a b c+R) := by ring
    _ = a*b*c := by rw [hsum]; ring
  have hrhs : d*R = R*L a b+c*R := by dsimp [d]; ring
  change R * L a b < c * deficit a b c + L a b + c
  omega

theorem actual_singleCentre_numerator_bound {a b c T v g : ℕ}
    (hs : Strict a b c) (ha : 13≤a) (hE : deficit a b c≤3*b)
    (hv : v≤4) (hLong : L a b<c) (hr : expected a b c=T*g) (hc : c=v*g) :
    T≤12 := by
  subst c
  have hcrit := expected_remainder_strict hs
  rw [hr] at hcrit
  exact singleCentre_numerator_bound ha rfl hE hv hLong hcrit

#print axioms actual_singleCentre_numerator_bound
end RectangularH3.LowDeficit.ThirdReducedTail
