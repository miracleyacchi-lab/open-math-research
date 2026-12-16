import GF5FactoredData
import Packed5WideSound
import Packed5FactoredCore

namespace RectangularH3.Packed5
open Matrix

theorem rel_cast {A : Tree} {f : Nat → Nat → Nat} {m n : Nat}
    (h : ∀ (i : Fin m) (j : Fin n), entry A i j % 5 = f i j % 5)
    (i : Fin m) (j : Fin n) : matrix A m n i j = (f i j : F) := by
  change (entry A i j : F) = (f i j : F)
  rw [← ZMod.natCast_mod _ 5, h i j, ZMod.natCast_mod]

theorem flat_eq {A B C : Tree} {m n k : Nat}
    (h : ∀ (i : Fin m) (j : Fin (n+k)), entry C i j % 5 = flatNat A B n i j % 5) :
    matrix C m (n+k) = GF5.flatCols (matrix A m n) (matrix B m k) := by
  ext i j
  rw [rel_cast h i j]
  refine Fin.addCases (fun x => ?_) (fun x => ?_) j
  · simp [GF5.flatCols,flatNat,matrix]
  · simp [GF5.flatCols,flatNat,matrix]

theorem radial_eq {X Y R : Tree} {a b r : Nat}
    (h : ∀ (i : Fin (a*b)) (t : Fin r), entry R i t % 5 = radNat X Y b i t % 5) :
    matrix R (a*b) r = GF5.radial (matrix X r a) (matrix Y r b) := by
  ext i t
  rw [rel_cast h i t]
  simp only [radNat,Nat.cast_mul]
  rfl

theorem arm_eq {X Y A : Tree} {a b r : Nat} (t : Fin r)
    (h : ∀ (i : Fin (a*b)) (j : Fin (a+b)), entry A i j % 5 = armNat X Y a b t i j % 5) :
    matrix A (a*b) (a+b) = GF5.arm (matrix X r a) (matrix Y r b) t := by
  ext i j
  rw [rel_cast h i j]
  refine Fin.addCases (fun x => ?_) (fun x => ?_) j
  · simp only [GF5.arm,Matrix.of_apply,finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,armNat,
      Fin.val_castAdd,if_pos x.isLt]
    change (↑(if x.val = i.val/b then entry Y t (i.val%b) else 0) : F) =
      if x = i.divNat then (entry Y t (i.val%b) : F) else 0
    simp [Fin.ext_iff]
  · simp only [GF5.arm,Matrix.of_apply,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,armNat,Fin.val_natAdd]
    simp only [if_neg (by omega : ¬ a+x.val<a),Nat.add_sub_cancel_left]
    change (↑(if x.val = i.val%b then entry X t (i.val/b) else 0) : F) =
      if x = i.modNat then (entry X t (i.val/b) : F) else 0
    simp [Fin.ext_iff]

theorem donor_eq {Z H G M : Tree} {a b c d e : Nat}
    (h : ∀ (i : Fin (c*2)) (j : Fin (d*(a+b))),
      entry M i j % 5 = donorNat Z H G a b c e i j % 5) :
    matrix M (c*2) (d*(a+b)) =
      GF5.donor (matrix Z d c) (fun k => matrix (.window H (k.val*2)) 2 e)
        (fun t => matrix (.window G (t.val*e)) e (a+b))
        (finSumFinEquiv : Fin c ⊕ Fin d ≃ Fin (c+d)) := by
  ext i j
  rw [rel_cast h i j]
  simp only [donorNat,Nat.cast_mul,dots_cast,GF5.donor,Matrix.of_apply,mul_apply,
    finSumFinEquiv_apply_right,Fin.val_natAdd]
  rfl

#print axioms donor_eq
end RectangularH3.Packed5
