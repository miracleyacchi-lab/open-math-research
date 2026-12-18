import SeamCyclicIdentity193

namespace RectangularH3.SmallWide

/-- The paper's strict bound for the next-next middle width. It follows
from a three-step telescoping discrepancy strictly shorter than one. -/
theorem seam_second_next_width193 {a : ℕ} [NeZero a] (h i : ZMod a) (b m : ℕ)
    (hΔ : (3:ℝ)/2 < 3*((b:ℝ)-m-(h.val:ℝ)/(a:ℝ))-b) :
    let u := seamMechanical193 h
    let K (j : ZMod a) : ℤ := (b:ℤ)-m-u j
    K (i+2) > (b:ℤ)-K i-K (i+1) := by
  let u := seamMechanical193 h
  let F (k : ZMod a) := seamOmega193 h k
  let H := (h.val:ℝ)/(a:ℝ)
  change (3:ℝ)/2 < 3*((b:ℝ)-m-H)-b at hΔ
  have q1 : i+1-1=i := by ring
  have q2 : i+2-1=i+1 := by ring
  have H0 : F i-F (i-1)=(u i:ℝ)-H := seamMechanical_diff193 h i
  have H1 : F (i+1)-F i=(u (i+1):ℝ)-H := by
    simpa only [F,u,H,q1] using seamMechanical_diff193 h (i+1)
  have H2 : F (i+2)-F (i+1)=(u (i+2):ℝ)-H := by
    simpa only [F,u,H,q2] using seamMechanical_diff193 h (i+2)
  have ha : (0:ℝ)<a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have high : F (i+2)≤0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ ha.le
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
  have low : -1 < F (i-1) := by
    change (-1:ℝ) < -((h*(i-1+1)).val:ℝ)/(a:ℝ)
    apply (lt_div_iff₀ ha).mpr
    have hh : ((h*(i-1+1)).val:ℝ)<a := by exact_mod_cast ZMod.val_lt (h*(i-1+1))
    linarith only [hh]
  have hK : (b:ℝ) <
      ((b:ℝ)-m-u i)+((b:ℝ)-m-u (i+1))+((b:ℝ)-m-u (i+2)) := by
    linarith only [H0,H1,H2,high,low,hΔ]
  change (b:ℤ)-m-u (i+2) > (b:ℤ)-((b:ℤ)-m-u i)-((b:ℤ)-m-u (i+1))
  have hKI : (b:ℤ) <
      ((b:ℤ)-m-u i)+((b:ℤ)-m-u (i+1))+((b:ℤ)-m-u (i+2)) := by exact_mod_cast hK
  omega

#print axioms seam_second_next_width193
end RectangularH3.SmallWide
