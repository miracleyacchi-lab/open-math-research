import Std

namespace Erdos1052.DirectSourceThird

theorem strict_of_complementary_factors
    (A B x Q : Int) (hA : 1 ≤ A) (hB : 1 ≤ B) (hx : 5 ≤ x)
    (hpow : Q < x → 2*Q ≤ x)
    (hprod : (A*x-1)*(B*x-1) = Q*x*x+1)
    (hnine : A*x-1 ≠ 9) (hfourteen : A*x-1 ≠ 14) : x < Q := by
  let z := A*B-Q
  have hcancel : (A+B)*x = (x*z)*x := by dsimp [z]; grind
  have hsum := Int.eq_of_mul_eq_mul_right (show x ≠ 0 by omega) hcancel
  have hz : 1 ≤ z := by
    apply Classical.byContradiction
    intro h
    have hnon := Int.mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ -z by omega)
    grind
  have hnon := Int.mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ B-1 by omega)
  have hsame : (A-1)*(B-1) = Q+1-(x-1)*z := by dsimp [z] at *; grind
  have hmin := Int.mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ z-1 by omega)
  have hq : x ≤ Q := by
    apply Classical.byContradiction
    intro h
    have := hpow (by omega)
    grind
  apply Classical.byContradiction
  intro h
  have hxeq : Q = x := by omega
  have hz1 : z = 1 := by
    apply Classical.byContradiction
    intro h
    have hm := Int.mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ z-2 by omega)
    grind
  have htwo : (A-1)*(B-1) = 2 := by grind
  have ha2 : 2 ≤ A := by
    apply Classical.byContradiction
    intro h
    have : A = 1 := by omega
    grind
  have hb2 : 2 ≤ B := by
    apply Classical.byContradiction
    intro h
    have : B = 1 := by omega
    grind
  have ha3 : A ≤ 3 := by
    have := Int.mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ B-2 by omega)
    grind
  have hb3 : B ≤ 3 := by
    have := Int.mul_nonneg (show 0 ≤ A-2 by omega) (show 0 ≤ B-1 by omega)
    grind
  have ha : A = 2 ∨ A = 3 := by omega
  have hb : B = 2 ∨ B = 3 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> grind

/-- If a root absorbs at least u units, then the source exponent 2*u+d
must exceed 3*u. Primality is used only to exclude the two composites. -/
theorem source_root_third
    (base u d p M A : Nat) (hbase : 2 ≤ base) (hx : 5 ≤ base^u)
    (hM : 1 ≤ M) (hA : 1 ≤ A) (hcharge : A * base^u = p+1)
    (hroot : p*M = base^(2*u+d)+1) (hp9 : p ≠ 9) (hp14 : p ≠ 14) :
    3*u+1 ≤ 2*u+d := by
  let x : Int := (base^u : Nat)
  let Q : Int := (base^d : Nat)
  have hpower : base^(2*u+d) = base^d * base^u * base^u := by
    rw [show 2*u+d = d+u+u by omega, Nat.pow_add, Nat.pow_add]
  have hroot' : (p : Int)*M = Q*x*x+1 := by
    rw [hpower] at hroot
    dsimp [x, Q]
    exact_mod_cast hroot
  have hcharge' : (A : Int)*x-1 = p := by
    have : (A : Int)*x = (p : Int)+1 := by dsimp [x]; exact_mod_cast hcharge
    omega
  let B : Int := (A : Int)*M-Q*x
  have hcompl : B*x = (M : Int)+1 := by
    dsimp [B]
    grind
  have hxi : 5 ≤ x := by dsimp [x]; exact_mod_cast hx
  have hBi : 1 ≤ B := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonneg (show 0 ≤ -B by omega) (show 0 ≤ x by omega)
    grind
  have hoff : Q < x → 2*Q ≤ x := by
    intro h
    dsimp [x, Q] at h ⊢
    have hltn : base^d < base^u := by exact_mod_cast h
    have hdu : d < u := by
      apply Classical.byContradiction
      intro hdu
      have := Nat.pow_le_pow_right (show 0 < base by omega) (show u ≤ d by omega)
      omega
    have hm := Nat.mul_le_mul_left (base^d) hbase
    have hnext := Nat.pow_le_pow_right (show 0 < base by omega) (show d+1 ≤ u by omega)
    rw [Nat.pow_succ] at hnext
    have : 2 * base^d ≤ base^u := by omega
    exact_mod_cast this
  have hprod : ((A : Int)*x-1)*(B*x-1) = Q*x*x+1 := by grind
  have hp9' : (A : Int)*x-1 ≠ 9 := by omega
  have hp14' : (A : Int)*x-1 ≠ 14 := by omega
  have hfinal := strict_of_complementary_factors (A : Int) B x Q
    (by exact_mod_cast hA) hBi hxi hoff hprod hp9' hp14'
  dsimp [x, Q] at hfinal
  have hlt : base^u < base^d := by exact_mod_cast hfinal
  have : u < d := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_right (show 0 < base by omega) (show d ≤ u by omega)
    omega
  omega

end Erdos1052.DirectSourceThird
