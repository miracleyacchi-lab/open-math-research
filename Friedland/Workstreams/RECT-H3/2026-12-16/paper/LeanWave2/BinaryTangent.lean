import PackedGF2
import SmallModGrid
import Mathlib.Algebra.BigOperators.Fin

/-!
# Soundness of the packed binary checks

A natural-number XOR simultaneously checks every target basis vector. The
entries of the right inverse are decoded from the very same numbers, not
assumed to be generic or to come from an unverified numerical rank.
-/

namespace RectangularH3.Binary

abbrev F := ZMod 2

def val (b : Bool) : F := if b then 1 else 0

def bit (m ell : Nat) : F := val (m.testBit ell)

theorem bit_zero (ell : Nat) : bit 0 ell = 0 := by simp [bit, val]

theorem bit_xor (x y ell : Nat) : bit (x ^^^ y) ell = bit x ell + bit y ell := by
  unfold bit
  rw [Nat.testBit_xor]
  cases x.testBit ell <;> cases y.testBit ell <;> decide

theorem bit_accum (f : Nat → Nat) (r ell : Nat) :
    bit (accum f r) ell = ∑ t : Fin r, bit (f t) ell := by
  induction r with
  | zero => simp [accum, bit_zero]
  | succ r ih =>
    rw [accum, bit_xor, ih, Fin.sum_univ_castSucc]
    rfl

theorem bit_block (d : Data) (a b c i j k t ell : Nat) :
    bit (block d a b c i j k t) ell =
      bit (word d.u (a*b*c) a t i) ell * (val (coeff d.y b t j) * val (coeff d.z c t k)) +
      val (coeff d.x a t i) * (bit (word d.v (a*b*c) b t j) ell * val (coeff d.z c t k)) +
      val (coeff d.x a t i) * (val (coeff d.y b t j) * bit (word d.w (a*b*c) c t k) ell) := by
  dsimp only [block]
  rw [bit_xor, bit_xor]
  cases coeff d.x a t i <;> cases coeff d.y b t j <;> cases coeff d.z c t k <;>
    simp [val, bit_zero]

theorem unpack {i j i' j' b : Nat} (hj : j < b) (hj' : j' < b)
    (h : i*b+j = i'*b+j') : i = i' ∧ j = j' := by
  have hjj : j = j' := by
    simpa only [Nat.mul_add_mod_of_lt hj, Nat.mul_add_mod_of_lt hj'] using
      congrArg (· % b) h
  rw [hjj] at h
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hj) (Nat.add_right_cancel h), hjj⟩

def index {a b c : Nat} (u : TensorIndex a b c) : Nat :=
  slot b c u.1 u.2.1 u.2.2

theorem index_injective {a b c : Nat} :
    Function.Injective (@index a b c) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
  change (i.val*b+j.val)*c+k.val = (i'.val*b+j'.val)*c+k'.val at h
  obtain ⟨hp,hk⟩ := unpack k.isLt k'.isLt h
  obtain ⟨hi,hj⟩ := unpack j.isLt j'.isLt hp
  exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hk))

def factor (x r a : Nat) (t : Fin r) (i : Fin a) : F :=
  val (coeff x a t i)

def response (d : Data) (a b c r : Nat) :
    Matrix (ArmIndex a b c r) (TensorIndex a b c) F :=
  fun (t,s) l => match s with
    | .inl i => bit (word d.u (a*b*c) a t i) (index l)
    | .inr (.inl j) => bit (word d.v (a*b*c) b t j) (index l)
    | .inr (.inr k) => bit (word d.w (a*b*c) c t k) (index l)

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

end RectangularH3.Binary
