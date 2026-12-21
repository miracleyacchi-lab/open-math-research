import ThirdG9BridgeCost
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.ThirdG9

/-- The special-source shape uses at most one star of degree q or
q+1 per distinct original donor. In its low-rank strip, the maximal
fractional loss per delivered edge is 1−(2r−1)/(2(q+1)).
This supplies the numerical margin for D=q(A+B−q−1), while guarding
the rank-two bridge's extra unit. It does not assume a join. -/
theorem g9_actual_large_q_loss_margin0203 (t q r A B : ℚ)
    (ht : 6≤t) (hq : 3≤q) (hqt : q≤t-2) (hr : 2≤r) (hrq : r≤q+1)
    (ha : t+q+1≤A) (hab : A≤B) :
    1 + q*(A+B-q-1)*(1-(2*r-1)/(2*(q+1))) ≤ (A-r)*(B-r) := by
  let u := q+1-r
  let w := B-A
  let s := A-(t+q+1)
  have hu : 0≤u := by dsimp [u]; linarith
  have hw : 0≤w := by dsimp [w]; linarith
  have hs : 0≤s := by dsimp [s]; linarith
  have hq1 : 0<q+1 := by linarith
  have hq0 : 0≤q := by linarith
  have hz : 0≤A+B-q-1 := by linarith
  have hrat : 1-(2*r-1)/(2*(q+1)) = (u+1/2)/(q+1) := by
    dsimp [u]
    field_simp [hq1.ne']
    ring
  have hquot : q/(q+1)≤1 := (div_le_iff₀ hq1).mpr (by linarith)
  have hpre : 0≤(A+B-q-1)*(u+1/2) :=
    mul_nonneg hz (by linarith)
  have hle := mul_le_mul_of_nonneg_right hquot hpre
  have hle' : q*(A+B-q-1)*(1-(2*r-1)/(2*(q+1))) ≤ (A+B-q-1)*(u+1/2) := by
    rw [hrat]
    calc
      _ = (q/(q+1))*((A+B-q-1)*(u+1/2)) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ 1*((A+B-q-1)*(u+1/2)) := hle
      _ = _ := one_mul _
  have hbase : 1≤t^2+u^2-(q+1)*u-t-(q+1)/2 := by
    have hsq := sq_nonneg (u-(q+1)/2)
    have hqSq := mul_nonneg (show 0≤t-(q+1) by linarith)
      (show 0≤t+(q+1) by linarith)
    have htSq := mul_nonneg (show 0≤t-6 by linarith) (show 0≤t by linarith)
    nlinarith only [ht,hqt,hsq,hqSq,htSq]
  have hw' : 0≤(t-1/2)*w := mul_nonneg (by linarith) hw
  have hs' : 0≤s*(2*t+s+w-1) := mul_nonneg hs (by linarith)
  have hEq :
      (A-r)*(B-r)-(A+B-q-1)*(u+1/2) =
        t^2+u^2-(q+1)*u-t-(q+1)/2+(t-1/2)*w+s*(2*t+s+w-1) := by
    dsimp [u,w,s]
    ring
  linarith only [hle',hbase,hw',hs',hEq]

#print axioms g9_actual_large_q_loss_margin0203
end RectangularH3.ThirdG9
