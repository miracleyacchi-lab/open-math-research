import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46

/-- Actual four-owner signed receiver demand, before truncation at zero. -/
def thirdFourDemand102 (a m D y h u v : ℤ) : ℤ :=
  (m-D-v)*(D+y+a-2-u-v) - (a*m+h-2*m-u-v)

/-- The exact demand identity from the four-owner paper, specialized later to
the two parity values possible at third gap. -/
theorem third_four_demand_identity102 (a m D y h u v : ℤ) :
    thirdFourDemand102 a m D y h u v =
      m*(D+y-u-v)-(D+v)*(D+y+a-2-u-v)-h+u+v := by
  unfold thirdFourDemand102
  ring

/-- All local signed capacity and uneven rectangular-donor conditions for
the third-gap instance of the four-owner chart.  The bits are ordered as
sending owner, full receiver, predecessor of partial receiver, receiver.
In particular the square/repeated-color special case cannot occur at t=3. -/
theorem third_four_signed_delivery102
    {a m D y h s t u v : ℤ}
    (ha : 4≤a) (hm : 9≤m)
    (hs : 0≤s ∧ s≤1) (ht : 0≤t ∧ t≤1)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1)
    (hword : y≤s+t+u+v)
    (hmode : (D=0 ∧ y=3 ∧ 3≤h) ∨ (D=1 ∧ y=1 ∧ 0≤h ∧ u+v≤1)) :
    let K := m-D-v
    let e := D+y+a-2-u-v
    let M := m+s
    let d := D+s+t
    let X := thirdFourDemand102 a m D y h u v
    3≤e ∧ 0≤d ∧ d≤K-1 ∧ K<M ∧ d-1≤M-K ∧
      X≤m*d ∧ max 0 X≤M*d := by
  dsimp only
  have he : 3≤D+y+a-2-u-v := by
    rcases hmode with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_,_⟩ <;> omega
  have hd : 0≤D+s+t := by
    rcases hmode with ⟨rfl,_,_⟩ | ⟨rfl,_,_,_⟩ <;> omega
  have hbelow : D+s+t≤m-D-v-1 := by
    rcases hmode with ⟨rfl,_,_⟩ | ⟨rfl,_,_,_⟩ <;> omega
  have hmstrict : m-D-v < m+s := by
    rcases hmode with ⟨rfl,rfl,_⟩ | ⟨rfl,_,_,_⟩ <;> omega
  have hdiff : D+s+t-1≤(m+s)-(m-D-v) := by omega
  have hprod : u+v≤(D+v)*(D+y+a-2-u-v)+h := by
    rcases hmode with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h,hpair⟩
    · rw [zero_add v]
      have hnn : 0≤v*(0+3+a-2-u-v) := mul_nonneg hv.1 (by omega)
      omega
    · have ht₂ : 1*(1+1+a-2-u-v)≤(1+v)*(1+1+a-2-u-v) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [one_mul] at ht₂
      omega
  have hc : m*(D+y-u-v)≤m*(D+s+t) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hX : thirdFourDemand102 a m D y h u v≤m*(D+s+t) := by
    rw [third_four_demand_identity102]
    omega
  have hM : m*(D+s+t)≤(m+s)*(D+s+t) := mul_le_mul_of_nonneg_right (by omega) hd
  exact ⟨he,hd,hbelow,hmstrict,hdiff,hX,
    max_le (mul_nonneg (by omega) hd) (le_trans hX hM)⟩

#print axioms third_four_demand_identity102
#print axioms third_four_signed_delivery102
end RectangularH3.EarlyTransport46
