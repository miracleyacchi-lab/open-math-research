import FourOwnerBits

namespace RectangularH3.FourOwner

/-- Signed receiver excess in the four-owner route. All source and receiver
bits are explicit: s,t are the donor and its full successor, and u,v are
the receiver's predecessor and the receiver. -/
def receiverDemand (a m D y h u v : ℤ) : ℤ :=
  m*(D+y-u-v) - (D+v)*(D+y+a-2-u-v)-h+u+v

theorem receiver_bound {a m D y h s t u v : ℤ}
    (ha : 4≤a) (hm : 1≤m) (hD : 0≤D) (hy : 0≤y) (hh : 0≤h)
    (hY : a*y≤4*h)
    (hs : 0≤s ∧ s≤1) (ht : 0≤t ∧ t≤1)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) (hfour : y≤s+t+u+v) :
    max 0 (receiverDemand a m D y h u v) ≤ m*(D+s+t) := by
  have he : 0≤D+y+a-2-u-v := by omega
  have hp : 0≤(D+v)*(D+y+a-2-u-v) := mul_nonneg (by omega) he
  have hnon : 0≤m*(D+s+t) := mul_nonneg (by omega) (by omega)
  rw [max_le_iff]
  refine ⟨hnon,?_⟩
  unfold receiverDemand
  by_cases hd : D=0
  · by_cases hz : y=0
    · subst D y
      have hh' : m*(-u-v)≤(-u-v) := by
        have H := mul_le_mul_of_nonpos_right hm (show -u-v≤0 by omega)
        simpa using H
      linarith
    · have hy1 : 1≤y := by omega
      have H := mul_le_mul_of_nonneg_right ha (show 0≤y by omega)
      have hh1 : 1≤h := by omega
      have hm' := mul_le_mul_of_nonneg_left (show D+y-u-v≤D+s+t by omega) (show 0≤m by omega)
      have hcase : (D+v)*(D+y+a-2-u-v)+h≥u+v := by
        have hv' : v=0 ∨ v=1 := by omega
        rcases hv' with hv'|hv'
        · omega
        · have hg := mul_le_mul (show (1:ℤ)≤D+v by omega)
              (show (1:ℤ)≤D+y+a-2-u-v by omega) (by omega) (by omega)
          simp at hg
          omega
      linarith
  · have hd1 : 1≤D := by omega
    have hh2 : 2≤(D+v)*(D+y+a-2-u-v) := by
      by_cases hv0 : v=0
      · simpa using (mul_le_mul (show (1:ℤ)≤D+v by omega)
          (show (2:ℤ)≤D+y+a-2-u-v by omega) (by omega) (by omega))
      · simpa using (mul_le_mul (show (2:ℤ)≤D+v by omega)
          (show (1:ℤ)≤D+y+a-2-u-v by omega) (by omega) (by omega))
    have hm' := mul_le_mul_of_nonneg_left (show D+y-u-v≤D+s+t by omega) (show 0≤m by omega)
    linarith

/-- In the only square receiving case with a derivative, leave one donor
label unused. The repeated-color construction needs no square full-rank
claim for all donor slots. -/
theorem square_leave_one {a m y h u : ℤ}
    (ha : 4≤a) (hm : 1≤m) (_hu : 0≤u ∧ u≤1) (hy : 0≤y)
    (_hh : 0≤h) (hY : a*y≤4*h) (hfour : y≤u+1) :
    max 0 (receiverDemand a m 0 y h u 0) ≤ m-1 := by
  have hh' : y≤h := by
    have q := mul_le_mul_of_nonneg_right ha hy
    omega
  have hpart : receiverDemand a m 0 y h u 0 = m*(y-u)-h+u := by unfold receiverDemand; ring
  rw [hpart,max_le_iff]
  constructor
  · omega
  by_cases H : y=u+1
  · rw [H,show u+1-u=1 by ring, mul_one]
    omega
  · have hu' : y≤u := by omega
    have H' := mul_le_mul_of_nonneg_right hm (show 0≤u-y by omega)
    nlinarith

/-- Exact donor-side and receiver-side dimension inequalities. -/
theorem slot_room {b m D s t v : ℤ} (hb : 3*D+8≤b) (hm : 2*m=b+D)
    (hs : s≤1) (ht : t≤1) (hv : 0≤v ∧ v≤1) :
    D+s+t+1≤b-m-v ∧ D+s+t-1≤m+s-(b-m-v) := by
  omega

#print axioms receiver_bound
#print axioms square_leave_one
#print axioms slot_room
end RectangularH3.FourOwner
