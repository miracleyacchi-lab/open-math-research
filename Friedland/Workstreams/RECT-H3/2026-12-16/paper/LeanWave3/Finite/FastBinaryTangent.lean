import PackedGF2Fast
import BinaryTangent

/-!
# Soundness of the packed binary checks

A natural-number XOR simultaneously checks every target basis vector. The
entries of the right inverse are decoded from the very same numbers, not
assumed to be generic or to come from an unverified numerical rank.
-/

namespace RectangularH3.FastBinary
open Binary (F val bit bit_zero bit_xor bit_accum index index_injective factor coeff accum)
theorem bit_block (d : Data) (a b c i j k t ell : Nat) :
    bit (block d a b c i j k t) ell =
      bit (word d.u a t i) ell * (val (coeff d.y b t j) * val (coeff d.z c t k)) +
      val (coeff d.x a t i) * (bit (word d.v b t j) ell * val (coeff d.z c t k)) +
      val (coeff d.x a t i) * (val (coeff d.y b t j) * bit (word d.w c t k) ell) := by
  dsimp only [block]
  rw [bit_xor, bit_xor]
  cases coeff d.x a t i <;> cases coeff d.y b t j <;> cases coeff d.z c t k <;>
    simp [val, bit_zero]

def response (d : Data) (a b c r : Nat) :
    Matrix (ArmIndex a b c r) (TensorIndex a b c) F :=
  fun (t,s) l => match s with
    | .inl i => bit (word d.u a t i) (index l)
    | .inr (.inl j) => bit (word d.v b t j) (index l)
    | .inr (.inr k) => bit (word d.w c t k) (index l)

/-- Exact product over F₂; no determinant, inverse or ambient elimination
is performed by the Lean kernel. -/
theorem matrix_identity {d : Data} {a b c r : Nat} (h : check d a b c r = true) :
    tangentMatrix (factor d.x r a) (factor d.y r b) (factor d.z r c) *
      response d a b c r = 1 := by
  ext ⟨i,j,k⟩ l
  let q := fun v : ArmIndex a b c r => response d a b c r v l
  change (tangentMatrix (factor d.x r a) (factor d.y r b) (factor d.z r c)).mulVec q
    (i,j,k) = _
  rw [tangentMatrix_action, Matrix.one_apply]
  calc
    _ = bit (accum (block d a b c i j k) r) (index l) := by
          rw [bit_accum]
          apply Finset.sum_congr rfl
          intro t _
          exact (bit_block d a b c i j k t (index l)).symm
    _ = _ := by
      rw [checked_row h, bit, Nat.testBit_two_pow]
      change val (decide (index (i,j,k) = index l)) = _
      simp [val, index_injective.eq_iff]

theorem binary_surjective {d : Data} {a b c r : Nat} (h : check d a b c r = true) :
    Function.Surjective
      (tangentMatrix (factor d.x r a) (factor d.y r b) (factor d.z r c)).mulVec :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, matrix_identity h⟩

theorem binary_span {d : Data} {a b c r : Nat} (h : check d a b c r = true) :
    ComplexSpan a b c r :=
  complexSpan_of_mod_tangent _ _ _ (binary_surjective h)

theorem binary_grid {d : Data} {a b c r : Nat}
    (hpos : 0 < a*b*c) (h : check d a b c r = true) :
    GridSpan a b c r :=
  grid_of_mod_tangent_of_modulus_le (p := 2) (by omega) _ _ _ (binary_surjective h)

#print axioms matrix_identity
#print axioms binary_span
#print axioms binary_grid

end RectangularH3.FastBinary
