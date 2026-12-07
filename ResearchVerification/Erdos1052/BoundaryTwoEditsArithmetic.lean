import Mathlib

namespace ResearchVerification

/-- Expansion of the two-isolated-row source equation. -/
theorem erdos1052_two_isolated_residual (A B C u v : ℤ)
    (h : C * (u*A-1) * (v*B-1) = u*v*(C*A*B-1)+1) :
    u*v-1 = C*(u*A+v*B-1) := by
  linear_combination h

/-- A common unchanged cofactor strictly below both dyadic multipliers is 1. -/
theorem erdos1052_two_isolated_common_cofactor (A B C u t : ℤ)
    (hu : 0 < u) (hc : 1 ≤ C) (hcu : C < u)
    (h : u*(u*t)-1 = C*(u*A+u*t*B-1)) : C = 1 := by
  have hd : C-1 = u*(C*A+C*t*B-u*t) := by
    linear_combination h
  by_contra hn
  have hx : 0 < C*A+C*t*B-u*t := by
    by_contra hneg
    have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu) (le_of_not_gt hneg)
    rw [← hd] at hh
    omega
  have hge : u ≤ u*(C*A+C*t*B-u*t) := by
    calc
      u = u*1 := by ring
      _ ≤ u*(C*A+C*t*B-u*t) :=
        mul_le_mul_of_nonneg_left (by omega) (le_of_lt hu)
  rw [← hd] at hge
  omega

/-- Distinct ordered powers of 2 cannot satisfy the two-row residual equation. -/
theorem erdos1052_two_isolated_multiplier_ratio (A B u t : ℤ)
    (hu : 0 < u) (ha : A % 2 = 1) (ht : t = 1 ∨ t % 2 = 0)
    (h : u*(u*t) = u*A+u*t*B) : t = 1 := by
  have hzero : u*(u*t-A-t*B) = 0 := by
    linear_combination h
  have hz : u*t-A-t*B = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hu)
  rcases ht with he | he
  · exact he
  · have heq : t = 2*(t/2) := by omega
    have ha' : A = t*(u-B) := by
      linear_combination -hz
    have ha'' : A = 2*((t/2)*(u-B)) := by
      calc
        A = t*(u-B) := ha'
        _ = (2*(t/2))*(u-B) := congrArg (fun x : ℤ => x*(u-B)) heq
        _ = 2*((t/2)*(u-B)) := by ring
    omega

/-- Two odd factors with sum divisible by 4 cannot have product 1 modulo 4. -/
theorem erdos1052_two_isolated_mod4 (A B : ℤ)
    (ha : A % 2 = 1) (hb : B % 2 = 1)
    (hs : (A+B) % 4 = 0) (hp : (A*B) % 4 = 1) : False := by
  have ha4 : A % 4 = 1 ∨ A % 4 = 3 := by omega
  have hb4 : B % 4 = 1 ∨ B % 4 = 3 := by omega
  rw [Int.add_emod] at hs
  rw [Int.mul_emod] at hp
  rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4
  · norm_num [ha4, hb4] at hs
  · norm_num [ha4, hb4] at hp
  · norm_num [ha4, hb4] at hp
  · norm_num [ha4, hb4] at hs

/-- Arithmetic obstruction for ordered dyadic multipliers, with their elementary
    divisibility/parity properties made explicit. This is not the original H2. -/
theorem erdos1052_two_isolated_impossible (A B C u t : ℤ)
    (haPos : 0 < A) (hbPos : 0 < B) (hu : 0 < u)
    (hc : 1 ≤ C) (hcu : C < u)
    (ha : A % 2 = 1) (hb : B % 2 = 1)
    (hu4 : u = 2 ∨ u % 4 = 0) (ht : t = 1 ∨ t % 2 = 0)
    (hold : (C*A*B) % 4 = 1) (holdLarge : 1 < C*A*B)
    (hbalance : C*(u*A-1)*(u*t*B-1) = u*(u*t)*(C*A*B-1)+1) : False := by
  have hr := erdos1052_two_isolated_residual A B C u (u*t) hbalance
  have hc1 := erdos1052_two_isolated_common_cofactor A B C u t hu hc hcu hr
  subst C
  have hm : u*(u*t) = u*A+u*t*B := by linear_combination hr
  have ht1 := erdos1052_two_isolated_multiplier_ratio A B u t hu ha ht hm
  subst t
  have hzero : u*(u-A-B)=0 := by linear_combination hm
  have hz := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hu)
  have hsum : A+B=u := by omega
  have hp : (A*B)%4=1 := by simpa using hold
  have hpLarge : 1 < A*B := by simpa using holdLarge
  rcases hu4 with hu2 | hu4
  · have hA : A=1 := by omega
    have hB : B=1 := by omega
    norm_num [hA,hB] at hpLarge
  · exact erdos1052_two_isolated_mod4 A B ha hb (by rw [hsum]; exact hu4) hp

#print axioms erdos1052_two_isolated_residual
#print axioms erdos1052_two_isolated_common_cofactor
#print axioms erdos1052_two_isolated_multiplier_ratio
#print axioms erdos1052_two_isolated_mod4
#print axioms erdos1052_two_isolated_impossible

end ResearchVerification
