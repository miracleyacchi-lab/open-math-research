import Mathlib

namespace ResearchVerification.Friedland

/-- Two different coefficients force the common cross evaluation to vanish. -/
theorem sourceStarCrossZero {F : Type*} [Field F]
    (a b e f : F) (hab : a ≠ b) (ha : e = a*f) (hb : e = b*f) : f = 0 := by
  have h : (a-b)*f = 0 := by rw [sub_mul, ← ha, ← hb, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)

/-- Cross capacity consumed by assigning j rows. -/
theorem sourceStarRowCapacity (m j : ℤ) :
    m*(m-1) - (m-j)*(m-j-1) = j*(2*m-j-1) := by ring

/-- The dimension count of a union of two square blocks, less diagonal labels. -/
theorem sourceStarPairCapacity (u v overlap : ℤ) :
    u*u+v*v-overlap-(u+v) = u*(u-1)+v*(v-1)-overlap := by ring

/-- The new family's distance from the next integral rank ratio is 3. -/
theorem sourceStarFamilyRatio (m u : ℤ) :
    (m+1)*((2*m+3)+((m+1)*u-3)+(m+2)*(u-2)-2) -
      (2*m+3)*((m+1)*u-3) = 3 := by ring

/-- The large group can spend all but its final two crossing directions. -/
theorem sourceStarFamilyLarge (m u : ℤ) :
    ((2*m+3)-(m+1))*(((m+1)*u-3)-(m+1)) -
      (((m+1)*(m+2)*(u-2)-1)-(m+1)) = m*(m+1)-2 := by ring

/-- The single small group has a genuinely larger routing demand. -/
theorem sourceStarFamilySmall (m u : ℤ) :
    ((2*m+3)-m)*(((m+1)*u-3)-m) -
      (((m+1)*(m+2)*(u-2)-1)-m) = m*(m+1)+((m+1)*u-3)-1 := by ring

/-- A rectangular capacity bound used in the two-shelf packing. -/
theorem sourceStarFamilyPacking (m u : ℤ) (hm : 2 ≤ m) (hu : 2*m+4 ≤ u) :
    (m+1)*(m+2) ≤ (m+1)*u-3 := by
  have h : 0 ≤ (m+1)*(u-2*m-4) := mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg m]

#print axioms sourceStarCrossZero
#print axioms sourceStarRowCapacity
#print axioms sourceStarPairCapacity
#print axioms sourceStarFamilyRatio
#print axioms sourceStarFamilyLarge
#print axioms sourceStarFamilySmall
#print axioms sourceStarFamilyPacking
end ResearchVerification.Friedland
