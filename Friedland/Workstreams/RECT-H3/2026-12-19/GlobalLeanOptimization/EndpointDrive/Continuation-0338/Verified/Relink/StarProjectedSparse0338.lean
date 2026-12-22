import StarProjectedPacked0338
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
open scoped BigOperators

theorem mod_surj_proj_sparse {a b c r n : ℕ} (hr : r≤24)
    (row : Fin n → TensorIndex a b c) (X Y Z B W Q : Tree)
    (hW : ∀ p : Fin (r*(a+(b+c))), W.at p = pack 8192 n (entry B p))
    (hrows : ∀ u : Fin n,projCheck (r:=r) row X Y Z W Q u=true) :
    Function.Surjective ((tangentMatrix
      (fun t : Fin r => fun i : Fin a => (fx X t i : ZMod 5))
      (fun t : Fin r => fun j : Fin b => (fx Y t j : ZMod 5))
      (fun t : Fin r => fun k : Fin c => (fx Z t k : ZMod 5))).submatrix row id).mulVec := by
  let _ : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
  let x : Fin r → Fin a → ZMod 5 := fun t i => fx X t i
  let y : Fin r → Fin b → ZMod 5 := fun t i => fx Y t i
  let z : Fin r → Fin c → ZMod 5 := fun t i => fx Z t i
  let A : Matrix (Fin n) (ArmIndex a b c r) (ZMod 5) := (tangentMatrix x y z).submatrix row id
  let R : Matrix (ArmIndex a b c r) (Fin n) (ZMod 5) := fun p l=>entry B (colId a b c r p) l
  have hprod : A * R=1 := by
    ext u l
    change (tangentMatrix x y z).mulVec (fun s=>R s l) (row u)=
      (1 : Matrix (Fin n) (Fin n) (ZMod 5)) u l
    rcases he : row u with ⟨i,j,k⟩
    rw [tangentMatrix_action,Matrix.one_apply]
    have h := proj_digit_mod hr row X Y Z B W Q u l hW (hrows u)
    rw [he] at h
    calc
      _ = (digit a b c r X Y Z B i j k l : ZMod 5) := by
        simp only [digit,Nat.cast_sum,arm,Nat.cast_add,Nat.cast_mul,R,x,y,z]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [←ZMod.natCast_mod _ 5,h];simp [Fin.val_inj]
  change Function.Surjective A.mulVec
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨R,hprod⟩

theorem complex_surj_proj_sparse {a b c r n : ℕ} (hr : r≤24)
    (row : Fin n → TensorIndex a b c) (X Y Z B W Q : Tree)
    (hW : ∀ p : Fin (r*(a+(b+c))), W.at p=pack 8192 n (entry B p))
    (hrows : ∀ u : Fin n,projCheck (r:=r) row X Y Z W Q u=true) :
    Function.Surjective ((tangentMatrix
      (fun t : Fin r => fun i : Fin a => (fx X t i : ℂ))
      (fun t : Fin r => fun j : Fin b => (fx Y t j : ℂ))
      (fun t : Fin r => fun k : Fin c => (fx Z t k : ℂ))).submatrix row id).mulVec := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
  let A : Matrix (Fin n) (ArmIndex a b c r) ℤ :=
    (tangentMatrix (fun t i => (fx X t i : ℤ))
      (fun t j => (fx Y t j : ℤ)) (fun t k => (fx Z t k : ℤ))).submatrix row id
  have hmod := mod_surj_proj_sparse hr row X Y Z B W Q hW hrows
  have hAmod : A.map (Int.castRingHom (ZMod 5)) =
      (tangentMatrix (fun t i => (fx X t i : ZMod 5))
        (fun t j => (fx Y t j : ZMod 5)) (fun t k => (fx Z t k : ZMod 5))).submatrix row id := by
    unfold A
    rw [←Matrix.submatrix_map,tangentMatrix_map]
    simp
  have hAcomplex : A.map (Int.castRingHom ℂ)=
      (tangentMatrix (fun t i => (fx X t i : ℂ))
        (fun t j => (fx Y t j : ℂ)) (fun t k => (fx Z t k : ℂ))).submatrix row id := by
    unfold A
    rw [←Matrix.submatrix_map,tangentMatrix_map]
    simp
  rw [←hAcomplex]
  exact int_matrix_surjective_of_mod A (hAmod ▸ hmod)

#print axioms mod_surj_proj_sparse
#print axioms complex_surj_proj_sparse
end RectangularH3.StarBlocks0338
