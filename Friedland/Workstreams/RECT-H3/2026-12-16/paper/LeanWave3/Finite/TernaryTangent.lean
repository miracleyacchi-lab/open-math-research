import PackedGF3
import BinaryTangent
namespace RectangularH3.Ternary

abbrev F := ZMod 3
def trit (x y : Bool) : F := (if x then 1 else 0) + (if y then 2 else 0)
def digit (w : W) (ell : Nat) : F := trit (w.1.testBit ell) (w.2.testBit ell)

theorem digit_add (v w : W) (l : Nat) : digit (add v w) l = digit v l + digit w l := by
  simp only [digit, add, norm, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases v.1.testBit l <;> cases v.2.testBit l <;> cases w.1.testBit l <;> cases w.2.testBit l <;> decide

theorem digit_select (w : W) (p q : Bool) (l : Nat) :
    digit (select w p q) l = digit w l * trit p q := by
  cases p <;> cases q <;> simp only [select, digit, Nat.zero_testBit]
  all_goals cases w.1.testBit l <;> cases w.2.testBit l <;> decide

theorem digit_mul (w : W) (x y : Bool × Bool) (l : Nat) :
    digit (mul w x y) l = digit w l * (trit x.1 x.2 * trit y.1 y.2) := by
  rw [mul,digit_select,digit_select,mul_assoc]

theorem digit_accum (f : Nat → W) (r l : Nat) :
    digit (accum f r) l = ∑ t : Fin r, digit (f t) l := by
  induction r with
  | zero => simp [accum,digit,trit]
  | succ r ih => rw [accum,digit_add,ih,Fin.sum_univ_castSucc]; rfl

def factor (p : W) (r a : Nat) (t : Fin r) (i : Fin a) : F :=
  trit (fac p a t i).1 (fac p a t i).2

def response (d : Data) (a b c r : Nat) :
    Matrix (ArmIndex a b c r) (TensorIndex a b c) F :=
  fun (t,s) l => match s with
    | .inl i => digit (resp d.u (a*b*c) a t i) (Binary.index l)
    | .inr (.inl j) => digit (resp d.v (a*b*c) b t j) (Binary.index l)
    | .inr (.inr k) => digit (resp d.w (a*b*c) c t k) (Binary.index l)

theorem matrix_identity {d : Data} {a b c r : Nat} (h : check d a b c r = true) :
    tangentMatrix (factor d.x r a) (factor d.y r b) (factor d.z r c) *
      response d a b c r = 1 := by
  ext ⟨i,j,k⟩ l
  let q := fun v : ArmIndex a b c r => response d a b c r v l
  change (tangentMatrix (factor d.x r a) (factor d.y r b) (factor d.z r c)).mulVec q
    (i,j,k) = _
  rw [tangentMatrix_action, Matrix.one_apply]
  calc
    _ = digit (accum (block d a b c i j k) r) (Binary.index l) := by
      rw [digit_accum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [block,digit_add,digit_mul,factor,q,response]
      ring
    _ = _ := by
      rw [checked_row h]
      simp only [digit,Nat.testBit_two_pow,Nat.zero_testBit]
      change trit (decide (Binary.index (i,j,k) = Binary.index l)) false = _
      simp [trit, Binary.index_injective.eq_iff]

theorem ternary_span {d : Data} {a b c r : Nat} (h : check d a b c r = true) :
    ComplexSpan a b c r :=
  complexSpan_of_mod_tangent _ _ _
    (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, matrix_identity h⟩)

theorem ternary_grid {d : Data} {a b c r : Nat}
    (hpos : 0 < a*b*c) (h : check d a b c r = true) : GridSpan a b c r :=
  grid_of_mod_tangent_of_modulus_le (p := 3) (by omega) _ _ _
    (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, matrix_identity h⟩)

#print axioms ternary_grid
end RectangularH3.Ternary
