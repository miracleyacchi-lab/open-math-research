import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Complex.Basic

/-! The two literal BOUNDARY three-plane tests on a marked triple.
The common first vector is fixed; third vectors have coordinates 101 and
011. These are two third marks, not three separately adjustable planes. -/
namespace RectangularH3.OddBoundary137

/-- Two full plane-valued tests eliminate the three input values on the
same common first vector when the three planes have zero intersection. -/
theorem three_planes_two_tests {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P Q R : Submodule ℂ V} (h : (P⊓Q)⊓R=⊥) {p q r : V}
    (hp : p∈P) (hq : q∈Q) (hr : r∈R) (test₁ : p+r=0) (test₂ : q+r=0) :
    p=0 ∧ q=0 ∧ r=0 := by
  have e₁ : p = -r := eq_neg_of_add_eq_zero_left test₁
  have e₂ : q = -r := eq_neg_of_add_eq_zero_left test₂
  have hp' : r∈P := by
    have H := P.neg_mem hp
    simpa [e₁] using H
  have hq' : r∈Q := by
    have H := Q.neg_mem hq
    simpa [e₂] using H
  have hx : r∈(P⊓Q)⊓R := ⟨⟨hp',hq'⟩,hr⟩
  have hz : r=0 := by simpa [h] using hx
  exact ⟨by simp [e₁,hz],by simp [e₂,hz],hz⟩

#print axioms three_planes_two_tests
end RectangularH3.OddBoundary137
