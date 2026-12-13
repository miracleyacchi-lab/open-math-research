import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionClosedSchurCore
import ResearchVerification.Friedland.SquareH2.EvenCountSchedule

/-! Adapter to the existing exact finite schedule gate. The first import
is staged from submission-kernel/ClosedSchurCore.lean in the isolated
verification checkout, not an already accepted permanent module.
Source candidate; requires strict checking after the core passes. -/
namespace ResearchVerification.Friedland.SquareH2.ExactCostBridge

open EvenCountSchedule ClosedSchurCore

/-- The previous enumerated condition is now a two-value integer test.
The factor four and +3 preserve the exact floor, including odd H. -/
def endpointTest (k u G H E : ℕ) : Prop :=
  if G=1 then fourAt k u G H 0 ≤ 4*(E:ℤ)+3
  else max (fourAt k u G H (max 0 ((H:ℤ)-2*u)))
    (fourAt k u G H (min (k:ℤ) H)) ≤ 4*(E:ℤ)+3

instance (k u G H E : ℕ) : Decidable (endpointTest k u G H E) := by
  unfold endpointTest
  infer_instance

theorem exactCost_of_endpointTest (k u G H E : ℕ)
    (hG : 1 ≤ G) (hH : H ≤ k+u)
    (h : endpointTest k u G H E) : exactCost k u G H E := by
  intro c x y z hr hc hzero hx hxu hy hyu hzx hzy
  have hG' : (1:ℤ) ≤ G := by exact_mod_cast hG
  have hH' : (H:ℤ) ≤ (k:ℤ)+u := by exact_mod_cast hH
  have hc' : (c.val:ℤ) ≤ k := by exact_mod_cast hc
  have hsum : (c.val:ℤ)+x.val+y.val+z.val ≤ H := by exact_mod_cast hr
  have hx' : x.val+c.val ≤ k := by omega
  have hy' : y.val+c.val ≤ k := by omega
  have hxz' : x.val+z.val ≤ u := by omega
  have hyz' : y.val+z.val ≤ u := by omega
  have hx'' : (x.val:ℤ)+(c.val:ℤ) ≤ k := by exact_mod_cast hx'
  have hy'' : (y.val:ℤ)+(c.val:ℤ) ≤ k := by exact_mod_cast hy'
  have hxz'' : (x.val:ℤ)+(z.val:ℤ) ≤ u := by exact_mod_cast hxz'
  have hyz'' : (y.val:ℤ)+(z.val:ℤ) ≤ u := by exact_mod_cast hyz'
  have hz' (he : (G:ℤ)=1) : (c.val:ℤ)=0 := by
    have hGn : G=1 := by exact_mod_cast he
    exact_mod_cast hzero hGn
  have htest : if (G:ℤ)=1 then fourAt k u G H 0 ≤ 4*(E:ℤ)+3
      else max (fourAt k u G H (max 0 ((H:ℤ)-2*u)))
        (fourAt k u G H (min (k:ℤ) H)) ≤ 4*(E:ℤ)+3 := by
    by_cases hG1 : G=1
    · subst G
      simpa [endpointTest] using h
    · have hne : (G:ℤ)≠1 := by
        intro he
        apply hG1
        exact_mod_cast he
      simpa only [endpointTest,if_neg hG1,if_neg hne] using h
  have hb := schur_of_endpoints (k:ℤ) (u:ℤ) (G:ℤ) (H:ℤ) (E:ℤ)
    (c.val:ℤ) (x.val:ℤ) (y.val:ℤ) (z.val:ℤ)
    (by positivity) (by positivity) hG' (by positivity) hH'
    (by positivity) hc' hz' (by positivity) (by positivity) (by positivity)
    (by omega) (by omega) hxz'' hyz'' hsum htest
  rw [← StructuredClosedBudget.cast_cost k u G c.val x.val y.val z.val
    hG hc hx hxu hy hyu hzx hzy] at hb
  exact_mod_cast hb

#print axioms exactCost_of_endpointTest

end ResearchVerification.Friedland.SquareH2.ExactCostBridge
