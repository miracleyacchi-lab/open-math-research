import Mathlib

/-! Exact dependencies of the 21 local columns of a width-two
satellite (uniform-satellite-overmark/PROOF.md, §3). The pivot inverse
is cleared over the integers, not merely checked modulo a prime.
A certificate needs only the selected 12-by-12 pivot inverse and
its nonzero scalar; the remaining dependencies are derived. -/

namespace ResearchVerification.Friedland.SatellitePivotDependencies

open scoped Matrix BigOperators

variable {I Q U : Type} [Fintype I] [Fintype U]
  [DecidableEq I] [DecidableEq U]

/-- Inject a chosen list of actual pivot columns into all local columns. -/
def selection (e : I ↪ U) : Matrix U I ℤ :=
  fun u i => if u=e i then 1 else 0

omit [Fintype I] [DecidableEq I] in
theorem select_eq (A : Matrix I U ℤ) (e : I ↪ U) :
    A*selection e=A.submatrix id e := by
  ext i j
  simp [selection,Matrix.mul_apply,Matrix.submatrix_apply,mul_ite]

/-- A scalar-cleared pivot inverse suffices to construct a genuine
integer kernel generator for every one of the original columns. -/
def dependencies (A : Matrix I U ℤ) (e : I ↪ U)
    (H : Matrix I I ℤ) (d : ℤ) : Matrix U U ℤ :=
  d • (1 : Matrix U U ℤ)-selection e*H*A

theorem dependency_zero (A : Matrix I U ℤ) (e : I ↪ U)
    (H : Matrix I I ℤ) (d : ℤ)
    (h : A.submatrix id e*H=d • (1 : Matrix I I ℤ)) :
    A*dependencies A e H d=0 := by
  have hAH : A*selection e*H=d • (1 : Matrix I I ℤ) := by
    rw [select_eq]
    exact h
  calc
    _ = d • A-(A*selection e*H)*A := by
      simp only [dependencies,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
        Matrix.mul_assoc]
    _ = 0 := by rw [hAH,Matrix.smul_mul,Matrix.one_mul,sub_self]

omit [DecidableEq I] in
/-- The kernel generator is a scalar times the identity on every
actual dependence. This accounts for all local dependency directions. -/
theorem acts_on_kernel (A : Matrix I U ℤ) (e : I ↪ U)
    (H : Matrix I I ℤ) (d : ℤ) (v : U → ℤ) (hv : A.mulVec v=0) :
    (dependencies A e H d).mulVec v=d • v := by
  rw [dependencies,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, hv,Matrix.mulVec_zero,sub_zero]

/-- If the local columns have actual support in the diagonal tile,
the same dependency vanishes in the full ambient matrix.
The inclusion is an actual coordinate embedding or any fixed
linear inclusion, not a rank assertion. -/
theorem ambient_zero (L : Matrix Q I ℤ) (A : Matrix I U ℤ)
    (e : I ↪ U) (H : Matrix I I ℤ) (d : ℤ)
    (h : A.submatrix id e*H=d • (1 : Matrix I I ℤ)) :
    (L*A)*dependencies A e H d=0 := by
  rw [Matrix.mul_assoc,dependency_zero A e H d h,Matrix.mul_zero]

#print axioms dependency_zero
#print axioms acts_on_kernel
#print axioms ambient_zero

end ResearchVerification.Friedland.SatellitePivotDependencies
