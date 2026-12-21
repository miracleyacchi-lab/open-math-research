import ThirdG8ActualSlope0203
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RectangularH3.ThirdG9
open scoped BigOperators

theorem g8_actual_slope_le_of_width0203 (m t r : ℕ)
    (hm : 2≤m) (hmt : m≤t) (hr : 0<r) :
    g8StarSlope0203 t r ≤ g8StarSlope0203 m r := by
  induction hmt with
  | refl => exact le_rfl
  | @step q hmq ih =>
    exact (g8_actual_slope_step0203 q r (hm.trans hmq) hr).trans ih

/-- Every original donor of size at most t is controlled by the same
largest-donor exact coefficient. The empty and singleton blocks carry
no star mass, but their radial count is retained. -/
theorem g8_actual_one_donor0203 (s : List Bool) (t r : ℕ) (hr : 0<r)
    (hSize : s.length≤t) :
    (s.length:ℚ)+g8StarSlope0203 t r*g8OneWayStarMass0203 s ≤
      (g8RankDP0027 s r:ℚ) := by
  by_cases hs : 2≤s.length
  · have h := mul_le_mul_of_nonneg_right
      (g8_actual_slope_le_of_width0203 s.length t r hs hSize hr)
      (show (0:ℚ) ≤ g8OneWayStarMass0203 s by positivity)
    have hh := g8_partial_star_dp_margin0203 s r hs hr
    linarith only [h,hh]
  · cases s with
    | nil => simp [g8OneWayStarMass0203,g8RankDP0027]
    | cons b xs =>
      have hxs : xs=[] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at hs
        omega)
      subst xs
      cases b
      · simpa [g8OneWayStarMass0203,g8RankDP0027,show r≠0 by omega]
      · cases r with
        | zero => omega
        | succ r =>
          cases r with
          | zero => norm_num [g8OneWayStarMass0203,g8RankDP0027]
          | succ r => norm_num [g8OneWayStarMass0203,g8RankDP0027,show 0≤(r:ℕ) by omega]

/-- Sum the bound on the actual disjoint donor fibres. The half-edge
count is independent of each normalized form, and charges each selected
ordinary star once before doubling its two orientations. -/
theorem g8_actual_all_ordinary_mass0203 {C : Type*} [Fintype C]
    (s : C → List Bool) (t r N D : ℕ) (hr : 0<r)
    (hWidth : ∀ c, (s c).length≤t)
    (hN : (∑ c, (s c).length)=N)
    (hD : 2*(∑ c,g8OneWayStarMass0203 (s c))=D) :
    (N:ℚ)+(g8StarSlope0203 t r/2)*D ≤ ∑ c, (g8RankDP0027 (s c) r : ℚ) := by
  classical
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun c _ => g8_actual_one_donor0203 (s c) t r hr (hWidth c)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  have hNQ : (∑ c,(s c).length : ℚ) = N := by exact_mod_cast hN
  have hDQ : (2:ℚ)*(∑ c,(g8OneWayStarMass0203 (s c) : ℚ))=D := by exact_mod_cast hD
  rw [hNQ] at hh
  nlinarith only [hh,congrArg (fun q : ℚ => g8StarSlope0203 t r*q) hDQ]

#print axioms g8_actual_one_donor0203
#print axioms g8_actual_all_ordinary_mass0203
end RectangularH3.ThirdG9
