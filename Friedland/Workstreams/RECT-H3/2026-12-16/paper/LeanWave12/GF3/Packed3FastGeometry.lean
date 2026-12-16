import Packed3FastGeometryCore
import Packed3FastRows
import GF3WideData

namespace RectangularH3.Packed3Fast
open Matrix Ternary

theorem trit_toNat (p q : Bool) : trit p q = ((p.toNat + 2*q.toNat : Nat) : F) := by
  cases p <;> cases q <;> decide

theorem matrix_cast (P : P) {m n : Nat} (i : Fin m) (j : Fin n) :
    matrix P m n i j = (repr P i j : F) := by
  unfold matrix digit repr
  apply trit_toNat

theorem rel_cast {A : P} {f : Nat → Nat → Nat} {m n : Nat}
    (h : ∀ (i : Fin m) (j : Fin n), repr A i j % 3 = f i j % 3)
    (i : Fin m) (j : Fin n) : matrix A m n i j = (f i j : F) := by
  rw [matrix_cast, ← ZMod.natCast_mod _ 3, h i j, ZMod.natCast_mod]

theorem radial_eq {X Y R : P} {a b r : Nat}
    (h : ∀ (i : Fin (a*b)) (t : Fin r), repr R i t % 3 = radialN X Y b i t % 3) :
    matrix R (a*b) r = GF3Wide.radial (matrix X r a) (matrix Y r b) := by
  ext i t
  rw [rel_cast h i t]
  simp only [radialN, Nat.cast_mul, GF3Wide.radial, Matrix.of_apply, matrix_cast]
  rfl

theorem flat_eq {A B C : P} {m n k : Nat}
    (h : ∀ (i : Fin m) (j : Fin (n+k)), repr C i j % 3 = flatN A B n i j % 3) :
    matrix C m (n+k) = GF3Wide.flatCols (matrix A m n) (matrix B m k) := by
  ext i j
  rw [rel_cast h i j]
  refine Fin.addCases (fun x => ?_) (fun x => ?_) j
  · simp [GF3Wide.flatCols,flatN,matrix_cast]
  · simp [GF3Wide.flatCols,flatN,matrix_cast]

theorem arm_eq {X Y A : P} {a b r : Nat} (t : Fin r)
    (h : ∀ (i : Fin (a*b)) (j : Fin (a+b)), repr A i j % 3 = armsN X Y a b t i j % 3) :
    matrix A (a*b) (a+b) = GF3Wide.arm (matrix X r a) (matrix Y r b) t := by
  ext i j
  rw [rel_cast h i j]
  refine Fin.addCases (fun x => ?_) (fun x => ?_) j
  · simp only [GF3Wide.arm,Matrix.of_apply,finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,armsN,
      Fin.val_castAdd,if_pos x.isLt,matrix_cast]
    change (↑(if x.val = i.val/b then repr Y t (i.val%b) else 0) : F) =
      if x = i.divNat then (repr Y t (i.val%b) : F) else 0
    simp [Fin.ext_iff]
  · simp only [GF3Wide.arm,Matrix.of_apply,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,armsN,Fin.val_natAdd,matrix_cast]
    simp only [if_neg (by omega : ¬ a+x.val<a),Nat.add_sub_cancel_left]
    change (↑(if x.val = i.val%b then repr X t (i.val/b) else 0) : F) =
      if x = i.modNat then (repr X t (i.val/b) : F) else 0
    simp [Fin.ext_iff]

#print axioms radial_eq
#print axioms flat_eq
#print axioms arm_eq
end RectangularH3.Packed3Fast
