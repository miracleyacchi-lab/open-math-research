import CentralCyclicPrefix0027

namespace RectangularH3.V21Windows

/-- V.6 lower bound P*≥G in exact cross-multiplied form. -/
theorem x3_G_lower0113 {a B b T U : ℤ}
    (ha : 4≤a) (hB : 0≤B) (hBb : B≤b) (hTU : T≤U) (hT : 0≤T)
    (hTL : T+6≤a+b-2) :
    let LB := a+B-2
    let L := a+b-2
    (B*max 6 (LB-U))*(2*L+T) ≤ (b*(L-T))*(2*LB+min U (LB-6)) := by
  dsimp only
  by_cases ht : U≤a+B-2-6
  · rw [max_eq_right (by omega : 6≤a+B-2-U), min_eq_left ht]
    have hmul : B*(2*(a+b-2)+T)≤b*(2*(a+B-2)+U) := by
      have hp := mul_nonneg (show 0≤b-B by omega) (show 0≤2*(a-2)+U by omega)
      have hq := mul_nonneg hB (show 0≤U-T by omega)
      nlinarith only [hp,hq]
    have hQ : 0≤B*(2*(a+b-2)+T) := mul_nonneg hB (by omega)
    have h := mul_le_mul (show a+B-2-U≤a+b-2-T by omega) hmul
      hQ (by omega : 0≤a+b-2-T)
    calc
      (B*(a+B-2-U))*(2*(a+b-2)+T) =
          (a+B-2-U)*(B*(2*(a+b-2)+T)) := by ring
      _ ≤ (a+b-2-T)*(b*(2*(a+B-2)+U)) := h
      _ = (b*(a+b-2-T))*(2*(a+B-2)+U) := by ring
  · rw [max_eq_left (by omega : a+B-2-U≤6),min_eq_right (by omega : a+B-2-6≤U)]
    have hmul : B*(2*(a+b-2)+T)≤b*(2*(a+B-2)+(a+B-2-6)) := by
      have hp := mul_nonneg (show 0≤b-B by omega) (show 0≤3*(a-2)-6 by omega)
      have hq := mul_nonneg hB (show 0≤a+b-2-6-T by omega)
      nlinarith only [hp,hq]
    have hQ : 0≤B*(2*(a+b-2)+T) := mul_nonneg hB (by omega)
    have h := mul_le_mul (show (6:ℤ)≤a+b-2-T by omega) hmul hQ (by omega : 0≤a+b-2-T)
    calc
      (B*6)*(2*(a+b-2)+T) = 6*(B*(2*(a+b-2)+T)) := by ring
      _ ≤ (a+b-2-T)*(b*(2*(a+B-2)+(a+B-2-6))) := h
      _ = (b*(a+b-2-T))*(2*(a+B-2)+(a+B-2-6)) := by ring

/-- Removes the floor/ceiling loss using the very same adjacent labels.
No assumption that the two ceiling errors are independent. -/
theorem x3_adjacent_width_bound0113 {a b m h i : ℤ}
    (ha : 0<a) :
    a*(2*m-b+floorJump0027 a h i+floorJump0027 a h (i+1)) ≤
      2*(a*m+h)-a*b+a-1 := by
  have h0 := floor_jump_omega0027 a h i
  have h1 := floor_jump_omega0027 a h (i+1)
  have hr := Int.emod_lt_of_pos (i*h) ha
  have hs := Int.emod_nonneg ((i+1+1)*h) (ne_of_gt ha)
  nlinarith only [h0,h1,hr,hs]

/-- Once the exact ceiling cross product and the clipped G lower bound
have been supplied, the signed rational condition consumed by both
threshold branches is a theorem, not a separate approximation. -/
theorem x3_slope_at_rank0113 {a b L t R m h d GN GD : ℤ}
    (hd : 0<2*L+t) (hGD : 0<GD)
    (hr : R=a*m+h) (hh : h<a)
    (hWidth : a*d≤2*R-a*b+a-1)
    (hceil : (R-1)*(2*L+t)<a*b*(L+t))
    (hG : GN*(2*L+t)≤b*(L-t)*GD)
    (ha : 0≤a) :
    a*GN-3*GD < (m-2*d+3)*(a*GD) := by
  have hp : a*(b*(L-t)) < (2*a*b-3*R+3)*(2*L+t) := by
    nlinarith only [hceil]
  have h₀ := mul_le_mul_of_nonneg_left hG ha
  have h₁ := mul_lt_mul_of_pos_right hp hGD
  have h₂ : (a*GN)*(2*L+t) < ((2*a*b-3*R+3)*GD)*(2*L+t) := by
    nlinarith only [h₀,h₁]
  have h₃ := Int.lt_of_mul_lt_mul_right h₂ (le_of_lt hd)
  have h₄ : 2*a*b-3*R < a*(m-2*d+3) := by
    nlinarith only [hr,hh,hWidth]
  have h₅ := mul_lt_mul_of_pos_right h₄ hGD
  nlinarith only [h₃,h₅]

#print axioms x3_G_lower0113
#print axioms x3_adjacent_width_bound0113
#print axioms x3_slope_at_rank0113

end RectangularH3.V21Windows
