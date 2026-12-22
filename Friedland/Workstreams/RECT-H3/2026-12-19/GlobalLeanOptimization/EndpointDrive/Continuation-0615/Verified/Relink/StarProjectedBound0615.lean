import StarProjectedSparse0338
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
open scoped BigOperators
private theorem pack_sum_bound0615 {ι} (s : Finset ι) (g : ι → ℕ → ℕ) (n : ℕ) :
    pack 8192 n (fun j => ∑ t ∈ s,g t j)=∑ t ∈ s,pack 8192 n (g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pack_const_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha,pack_add,ih]

private theorem proj_wide_eq_bound0615 {a b c r n : ℕ} (X Y Z B W : Tree) (i : Fin a) (j : Fin b) (k : Fin c)
    (hW : ∀ p : Fin (r*(a+(b+c))), W.at p = pack 8192 n (entry B p)) :
    wide a b c r X Y Z W i j k=pack 8192 n (digit a b c r X Y Z B i j k) := by
  unfold wide digit
  rw [pack_sum_bound0615]
  apply Finset.sum_congr rfl
  intro t _
  simp only [arm,pack_add,pack_mul,hW]

theorem proj_digit_mod_bound0615 {a b c r n : ℕ} (row : Fin n → TensorIndex a b c) (X Y Z B W Q : Tree) (u l : Fin n)
    (hBound : ∀ z : ℕ, z<n → digit a b c r X Y Z B (row u).1 (row u).2.1 (row u).2.2 z <8192)
    (hW : ∀ p : Fin (r*(a+(b+c))), W.at p = pack 8192 n (entry B p))
    (h : projCheck (r:=r) row X Y Z W Q u =true) :
    digit a b c r X Y Z B (row u).1 (row u).2.1 (row u).2.2 l % 5 =
      if u.val=l.val then 1 else 0 := by
  have hp := eq_of_beq h
  change wide a b c r X Y Z W (row u).1 (row u).2.1 (row u).2.2=pack 8192 n (rhs Q u) at hp
  rw [proj_wide_eq_bound0615 X Y Z B W _ _ _ hW] at hp
  have hh := pack_inj_bounded (by decide : 0<8192)
    hBound
    (fun z _ => show rhs Q u z <8192 by unfold rhs; split <;> omega)
    hp l l.isLt
  rw [hh]
  unfold rhs
  split <;> omega


theorem mod_surj_proj_sparse_bound0615 {a b c r n : ℕ} (row : Fin n → TensorIndex a b c) (X Y Z B W Q : Tree)
    (hBound : ∀ (u : Fin n) (z : ℕ), z<n → digit a b c r X Y Z B (row u).1 (row u).2.1 (row u).2.2 z <8192)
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
    have h := proj_digit_mod_bound0615 row X Y Z B W Q u l (hBound u) hW (hrows u)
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

theorem complex_surj_proj_sparse_bound0615 {a b c r n : ℕ} (row : Fin n → TensorIndex a b c) (X Y Z B W Q : Tree)
    (hBound : ∀ (u : Fin n) (z : ℕ), z<n → digit a b c r X Y Z B (row u).1 (row u).2.1 (row u).2.2 z <8192)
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
  have hmod := mod_surj_proj_sparse_bound0615 row X Y Z B W Q hBound hW hrows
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


#print axioms proj_digit_mod_bound0615
#print axioms complex_surj_proj_sparse_bound0615
end RectangularH3.StarBlocks0338
