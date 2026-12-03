import Mathlib

/-! Arithmetic consequences of polynomial Grassmann distance.
The geometric inequalities are assumptions, not formally established here.
Uncompiled research candidate. -/
namespace FriedlandDegreeDistance

theorem lower_from_shared (delta degree t D U : ℕ)
    (h : delta ≤ t * degree + D) (hU : D ≤ U) :
    delta ≤ t * degree + U := by
  omega

theorem two_direction (delta degree : ℕ)
    (h : delta ≤ 1 * degree + 0) : delta ≤ degree := by
  simpa using h

theorem four_six_eight (delta alpha : ℕ)
    (hD : 12 ∣ delta) (hU : delta ≤ 12)
    (hlo : delta ≤ alpha) (hhi : 12 * alpha + delta + 48 ≤ 192) :
    delta = 0 := by
  obtain ⟨k, hk⟩ := hD
  omega

theorem coprime_3_11_17 (delta p alpha beta gamma : ℕ)
    (hp : delta + p = 10) (hd : 0 < delta)
    (ha : 0 < alpha) (hb : 0 < beta) (hc : 0 < gamma)
    (hA : alpha + 1 ≤ p) (hB : beta + 2 ≤ p) (hC : gamma + 2 ≤ p)
    (hlo : delta ≤ beta)
    (da : 3 ∣ 20 * alpha + delta) (db : 11 ∣ 20 * beta + delta)
    (dc : 17 ∣ 20 * gamma + delta) : False := by
  obtain ⟨u, hu⟩ := da
  obtain ⟨v, hv⟩ := db
  obtain ⟨w, hw⟩ := dc
  omega

theorem coprime_4_10_23 (delta p alpha beta gamma : ℕ)
    (hp : delta + p = 10) (hd : 0 < delta)
    (ha : 0 < alpha) (hb : 0 < beta) (hc : 0 < gamma)
    (hA : alpha + 1 ≤ p) (hB : beta + 2 ≤ p) (hC : gamma + 2 ≤ p)
    (hlo : delta ≤ beta)
    (da : 4 ∣ 27 * alpha + delta) (db : 10 ∣ 27 * beta + delta)
    (dc : 23 ∣ 27 * gamma + delta) : False := by
  obtain ⟨u, hu⟩ := da
  obtain ⟨v, hv⟩ := db
  obtain ⟨w, hw⟩ := dc
  omega

end FriedlandDegreeDistance
