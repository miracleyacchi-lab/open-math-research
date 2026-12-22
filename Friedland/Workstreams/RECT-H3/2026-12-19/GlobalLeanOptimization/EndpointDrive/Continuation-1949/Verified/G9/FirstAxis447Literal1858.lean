import Packed5WideSound
import SmallModGrid
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.FirstAxis4Local1858
open Packed5

def evalCoeffs (X Y Z : Tree) (s v : Nat) : Nat :=
  let i := s/28
  let j := (s/7)%4
  let k := s%7
  let t := v/15
  let u := v%15
  if u<4 then if u=i then entry Y t j * entry Z t k else 0
  else if u<8 then if u-4=j then entry X t i * entry Z t k else 0
  else if u-8=k then entry X t i * entry Y t j else 0

def rowId : TensorIndex 4 4 7 ≃ Fin 112 :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def colId : ArmIndex 4 4 7 9 ≃ Fin 135 :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finProdFinEquiv

theorem readback (X Y Z A : Tree)
    (hrs : ∀ (i : Fin 112) (j : Fin 135), entry A i j % 5 = evalCoeffs X Y Z i j % 5) :
    (matrix A 112 135).submatrix rowId colId =
      tangentMatrix (fun t i => (entry X t i : F))
        (fun t j => (entry Y t j : F)) (fun t k => (entry Z t k : F)) := by
  ext ⟨i,j,k⟩ ⟨t,e⟩
  change (entry A (rowId (i,j,k)) (colId (t,e)) : F) = _
  rw [← ZMod.natCast_mod _ 5, hrs, ZMod.natCast_mod]
  have hi : (↑(rowId (i,j,k)) : Nat)/28 = i.val := by
    change (k.val+7*j.val+28*i.val)/28 = i.val
    omega
  have hj : ((↑(rowId (i,j,k)) : Nat)/7)%4 = j.val := by
    change ((k.val+7*j.val+28*i.val)/7)%4 = j.val
    omega
  have hk : (↑(rowId (i,j,k)) : Nat)%7 = k.val := by
    change (k.val+7*j.val+28*i.val)%7 = k.val
    omega
  rcases e with h | h | h
  · have ht : (↑(colId (t,Sum.inl h)) : Nat)/15 = t.val := by
      change (h.val+15*t.val)/15 = t.val
      omega
    have hu : (↑(colId (t,Sum.inl h)) : Nat)%15 = h.val := by
      change (h.val+15*t.val)%15 = h.val
      omega
    simp only [evalCoeffs, hi, hj, hk, ht, hu, if_pos h.isLt, tangentMatrix,
      Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, Fin.val_inj]
  · have ht : (↑(colId (t,Sum.inr (Sum.inl h))) : Nat)/15 = t.val := by
      change (4+h.val+15*t.val)/15 = t.val
      omega
    have hu : (↑(colId (t,Sum.inr (Sum.inl h))) : Nat)%15 = 4+h.val := by
      change (4+h.val+15*t.val)%15 = 4+h.val
      omega
    simp only [evalCoeffs, hi, hj, hk, ht, hu, if_neg (by omega : ¬ 4+h.val<4),
      if_pos (by omega : 4+h.val<8), show 4+h.val-4=h.val by omega,
      tangentMatrix, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, Fin.val_inj]
  · have ht : (↑(colId (t,Sum.inr (Sum.inr h))) : Nat)/15 = t.val := by
      change (4+(4+h.val)+15*t.val)/15 = t.val
      omega
    have hu : (↑(colId (t,Sum.inr (Sum.inr h))) : Nat)%15 = 8+h.val := by
      change (4+(4+h.val)+15*t.val)%15 = 8+h.val
      omega
    simp only [evalCoeffs, hi, hj, hk, ht, hu, if_neg (by omega : ¬ 8+h.val<4),
      if_neg (by omega : ¬ 8+h.val<8), show 8+h.val-8=h.val by omega,
      tangentMatrix, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, Fin.val_inj]

theorem grid_of_physical_product (X Y Z A B : Tree)
    (hrs : ∀ (i : Fin 112) (j : Fin 135), entry A i j % 5 = evalCoeffs X Y Z i j % 5)
    (hprod : matrix A 112 135 * matrix B 135 112 = 1) :
    GridSpan 4 4 7 9 := by
  let _ : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
  refine grid_of_mod_tangent_of_modulus_le (p:=5) (by decide)
    (fun t i => (entry X t i : F)) (fun t j => (entry Y t j : F))
    (fun t k => (entry Z t k : F)) ?_
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨(matrix B 135 112).submatrix colId rowId, ?_⟩
  calc
    _ = (matrix A 112 135).submatrix rowId colId *
        (matrix B 135 112).submatrix colId rowId :=
      congrArg (fun C => C * (matrix B 135 112).submatrix colId rowId)
        (readback X Y Z A hrs).symm
    _ = (matrix A 112 135 * matrix B 135 112).submatrix rowId rowId :=
      Matrix.submatrix_mul_equiv (matrix A 112 135) (matrix B 135 112) rowId colId rowId
    _ = (1 : Matrix (Fin 112) (Fin 112) F).submatrix rowId rowId :=
      congrArg (fun C : Matrix (Fin 112) (Fin 112) F => C.submatrix rowId rowId) hprod
    _ = 1 := Matrix.submatrix_one_equiv rowId

#print axioms readback
#print axioms grid_of_physical_product
end RectangularH3.FirstAxis4Local1858
