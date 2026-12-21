import G29Small01Degree0925
import Mathlib.Algebra.Ring.GeomSum

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open Polynomial Finset Finset.HasAntidiagonal
open scoped BigOperators
private abbrev base : ℕ := 2^40

def polyLaneMask (c m : ℕ) : ℕ := c * ((base^m - 1)/(base-1))

private theorem mask_sum (c m : ℕ) :
    polyLaneMask c m = c * ∑ i ∈ range m, base^i := by
  have h := geom_sum_mul_add (base-1) m
  have hbase : base-1+1 = base := by decide
  rw [hbase] at h
  have hpred : base^m - 1 = (∑ i ∈ range m, base^i) * (base-1) := by omega
  unfold polyLaneMask
  rw [hpred, Nat.mul_div_left _ (by decide : 0 < base - 1)]

private theorem mask_succ (c m : ℕ) :
    polyLaneMask c (m+1) = c + base * polyLaneMask c m := by
  rw [mask_sum,mask_sum,Finset.sum_range_succ']
  simp only [pow_zero,pow_succ',← Finset.mul_sum]
  ring

private theorem digit_mask {c m i : ℕ} (hc : c<base) (hi : i<m) :
    digit base (polyLaneMask c m) i = c := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero =>
      simp [digit,mask_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    | succ i =>
      rw [← digit_of_tail,mask_succ,Nat.add_mul_div_left _ _ (by decide : 0 < base),
        Nat.div_eq_of_lt hc,zero_add]
      exact ih (by omega)

theorem poly_lane_bound_0925 {w c m i : ℕ}
    (hc : c<base) (h : w &&& polyLaneMask c m = w) (hi : i<m) :
    digit base w i ≤ c := by
  have hd (a b : ℕ) :
      digit base (a &&& b) i = digit base a i &&& digit base b i := by
    simp only [digit,base,← pow_mul,← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  have hh := congrArg (fun w => digit base w i) h
  rw [hd,digit_mask hc hi] at hh
  rw [← hh]
  exact Nat.and_le_right

theorem decoded_prefix_bound_0925 {w c m l i : ℕ}
    (hc : c<base) (h : w &&& polyLaneMask c m = w) (hl : l ≤ m) :
    (NatTape w l).coeff i ≤ c := by
  rw [natTape_coeff]
  split
  · exact poly_lane_bound_0925 hc h (by omega)
  · omega

theorem poly_coeff_prod_bound_0925 (A B : ℕ[X]) (i : ℕ)
    (ha : ∀ j, A.coeff j ≤ 1023) (hb : ∀ j, B.coeff j ≤ 1023) :
    (A*B).coeff i ≤ (i+1)*(1023*1023) := by
  rw [coeff_mul]
  calc
    _ ≤ ∑ p ∈ antidiagonal i, (1023*1023 : ℕ) := by
      apply Finset.sum_le_sum
      intro p _
      exact Nat.mul_le_mul (ha _) (hb _)
    _ = _ := by simp [Finset.Nat.card_antidiagonal]

#print axioms poly_lane_bound_0925
#print axioms decoded_prefix_bound_0925
#print axioms poly_coeff_prod_bound_0925
end RectangularH3.Krylov.Small01LeftPolyTapes
