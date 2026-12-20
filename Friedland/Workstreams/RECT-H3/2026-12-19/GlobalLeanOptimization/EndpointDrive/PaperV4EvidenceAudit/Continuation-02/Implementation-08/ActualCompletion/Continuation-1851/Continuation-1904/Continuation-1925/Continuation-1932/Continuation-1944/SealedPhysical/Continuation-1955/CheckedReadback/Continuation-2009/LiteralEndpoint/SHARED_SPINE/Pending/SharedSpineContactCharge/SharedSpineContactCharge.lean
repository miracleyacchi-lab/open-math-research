import SharedSpineChargeReduction
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.SharedSpine

theorem contact_charge_cleared (alpha x u w m j s H k : ℚ)
    (ha : 0 < alpha) (hax : alpha ≤ x) (hx1 : x ≤ 1)
    (hu : 0 < u) (hu1 : u ≤ 1) (hw : 0 < w) (hm : 0 < m) (hj : 0 ≤ j)
    (hH : 0 < H) (hk : 0 ≤ k)
    (hs : u*alpha*w < x*s)
    (hmove : H*x < m*(x+u))
    (hSchubert : k*(m+j)*s ≤ (w+s)*H) :
    alpha*(k*u) < (1+u)*(1+alpha*u) := by
  have hx := ha.trans_le hax
  have hs0 : 0 < s := by
    have h := (mul_pos (mul_pos hu ha) hw).trans hs
    exact pos_of_mul_pos_right h hx.le
  have hbase : k*m*s ≤ (w+s)*H := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : m ≤ m+j) hk) hs0.le).trans hSchubert
  have hfirst : (u*alpha)*(w+s) < (x+u*alpha)*s := by nlinarith only [hs]
  have h2 : ((x+u*alpha)*s)*H < ((x+u*alpha)*s)*(m*(x+u)/x) := by
    apply mul_lt_mul_of_pos_left ((lt_div_iff₀ hx).2 hmove)
    exact mul_pos (add_pos hx (mul_pos hu ha)) hs0
  have h3 : (u*alpha)*(k*m*s) < ((x+u*alpha)*s)*(m*(x+u)/x) := calc
    _ ≤ (u*alpha)*((w+s)*H) := mul_le_mul_of_nonneg_left hbase (mul_nonneg hu.le ha.le)
    _ = ((u*alpha)*(w+s))*H := by ring
    _ < ((x+u*alpha)*s)*H := mul_lt_mul_of_pos_right hfirst hH
    _ < _ := h2
  have h4 : (m*s)*(alpha*(k*u)) < (m*s)*((x+u*alpha)*((x+u)/x)) := by
    convert h3 using 1 <;> ring
  have hbound : (x+u*alpha)*((x+u)/x) ≤ (1+u)*(1+alpha*u) := by
    have hp : u*u*alpha ≤ x := calc
      _ ≤ 1*1*alpha := mul_le_mul_of_nonneg_right
        (mul_le_mul hu1 hu1 hu.le (by norm_num)) ha.le
      _ ≤ x := by simpa using hax
    have hpos : 0 ≤ (1-x)*(x-u*u*alpha) :=
      mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hp)
    apply (mul_le_mul_iff_right₀ hx).1
    have hsimp : (x+u*alpha)*((x+u)/x)*x = (x+u*alpha)*(x+u) := by
      rw [mul_assoc, div_mul_cancel₀ _ hx.ne']
    rw [hsimp]
    nlinarith only [hpos]
  exact (lt_of_mul_lt_mul_left h4 (mul_nonneg hm.le hs0.le)).trans_le hbound

/-- SHARED_SPINE §2 (4) from actual proper-support dimension inputs.
The same-record movement and Schubert inputs are still hypotheses. -/
theorem exact_contact_to_charge (L c f w m j s H k : ℚ)
    (hL : 0 < L) (hLc : L < c) (hf : 0 < f) (hfL : f ≤ L)
    (hw : 0 < w) (hm : 0 < m) (hj : 0 ≤ j)
    (hH : m ≤ H) (hk : 0 ≤ k)
    (hrel : m+j=L-w) (hS : s=L+f-H-w)
    (hmove : (c-w)*(H-m) < c*(f/L)*m)
    (hSchubert : k*(m+j)*s ≤ (w+s)*H) :
    k*(f/L) < (1+f/L)*(1/(1-L/c)+f/L) := by
  let u := f/L
  let alpha := 1-L/c
  let x := 1-w/c
  have hc : 0 < c := hL.trans hLc
  have hu : 0 < u := div_pos hf hL
  have hu1 : u ≤ 1 := (div_le_one hL).2 hfL
  have ha : 0 < alpha := sub_pos.mpr ((div_lt_one hc).2 hLc)
  have hax : alpha ≤ x := by
    have H := div_le_div_of_nonneg_right (by linarith : w ≤ L) hc.le
    dsimp only [alpha,x]; linarith
  have hx1 : x ≤ 1 := sub_le_self _ (div_nonneg hw.le hc.le)
  have hx : 0 < x := ha.trans_le hax
  have hcx : c*x=c-w := by
    dsimp only [x]
    field_simp
  have huL : u*L=f := div_mul_cancel₀ f hL.ne'
  have hgeom : x*(H-m)<u*m := by
    apply (mul_lt_mul_iff_left₀ hc).1
    calc
      _ = (c-w)*(H-m) := by rw [← hcx]; ring
      _ < _ := hmove
      _ = _ := by ring
  have hm' : H*x < m*(x+u) := by nlinarith only [hgeom]
  have hX : L*x - (L-w) = alpha*w := by
    dsimp only [x, alpha]
    ring
  have hS' : u*L ≤ (H-m)+s := by linarith only [hrel,hS,huL,hj]
  have hs : u*alpha*w < x*s := by
    have hsum := mul_le_mul_of_nonneg_left hS' hx.le
    have htop := mul_le_mul_of_nonneg_left (show m ≤ L-w by linarith) hu.le
    have hex : x*(u*L) - u*(L-w) = u*alpha*w := by
      calc
        _ = u*(L*x-(L-w)) := by ring
        _ = _ := by rw [hX]; ring
    nlinarith only [hsum, htop, hgeom, hex]
  have hF := contact_charge_cleared alpha x u w m j s H k ha hax hx1 hu hu1 hw hm hj
    (hm.trans_le hH) hk hs hm' hSchubert
  have he : alpha*((1+u)*(1/alpha+u)) = (1+u)*(1+alpha*u) := by field_simp
  rw [← he] at hF
  exact lt_of_mul_lt_mul_left hF ha.le

#print axioms contact_charge_cleared
#print axioms exact_contact_to_charge
end RectangularH3.SharedSpine
