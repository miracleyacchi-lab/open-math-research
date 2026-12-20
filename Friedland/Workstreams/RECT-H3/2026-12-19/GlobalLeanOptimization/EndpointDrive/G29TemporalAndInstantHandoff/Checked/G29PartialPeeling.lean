import G29SparsePeeling

namespace RectangularH3.SparsePeeling

open Matrix
open scoped BigOperators

def after {n k : ℕ} (hk : k ≤ n) (i : Fin (n-k)) : Fin n :=
  ⟨k+i.val,by have := i.isLt; omega⟩

private theorem det_of_first {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (h : (∀ i : Fin n, A 0 i.succ = 0) ∨ (∀ i : Fin n, A i.succ 0 = 0)) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rcases h with hr|hc
  · rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    simp [hr]
  · rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
    simp [hc]

/-- Independently check removal ranks and only the tail determinant.  At
a pivot the indicated row or column is singleton in the remaining square. -/
theorem det_nonzero_of_partial {K : Type*} [Field K] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hk : k≤n) (rowFirst : Fin n → Bool)
    (h : ∀ i j, A i j ≠ 0 → (i.val < k → i < j → rowFirst i = false) ∧
                                 (j.val < k → j < i → rowFirst j = true))
    (hd : ∀ i : Fin n, i.val < k → A i i≠0)
    (ht : (A.submatrix (after hk) (after hk)).det ≠ 0) :
    A.det ≠ 0 := by
  induction n generalizing k with
  | zero =>
    have hk0 : k=0 := by omega
    subst k
    have hf : (after hk : Fin (0-0) → Fin 0) = id := by funext i; exact Fin.elim0 i
    simpa only [hf,Matrix.submatrix_id_id] using ht
  | succ n ih =>
    cases k with
    | zero =>
      have hf : (after hk : Fin (n+1-0) → Fin (n+1)) = id := by
        funext i; apply Fin.ext; simp [after]
      simpa only [hf,Matrix.submatrix_id_id] using ht
    | succ k =>
      have hs : k≤n := by omega
      let B : Matrix (Fin n) (Fin n) K := A.submatrix Fin.succ Fin.succ
      have hr : (∀ i : Fin n, A 0 i.succ=0) ∨ (∀ i : Fin n, A i.succ 0=0) := by
        cases he : rowFirst 0 with
        | true =>
          left
          intro i
          by_contra hn
          have hh := (h 0 i.succ hn).1 (by simp) (Fin.succ_pos i)
          simp [he] at hh
        | false =>
          right
          intro i
          by_contra hn
          have hh := (h i.succ 0 hn).2 (by simp) (Fin.succ_pos i)
          simp [he] at hh
      have hp : A 0 0 ≠ 0 := hd 0 (by simp)
      have hb : B.det ≠ 0 := ih B hs (fun i => rowFirst i.succ) (by
        intro i j hij
        change A i.succ j.succ ≠ 0 at hij
        have h0 := h i.succ j.succ hij
        exact ⟨fun hi hij' => h0.1 (by simpa using hi) (Fin.succ_lt_succ_iff.mpr hij'),
          fun hj hji => h0.2 (by simpa using hj) (Fin.succ_lt_succ_iff.mpr hji)⟩) (by
        intro i hi
        exact hd i.succ (by simpa using hi)) (by
        let E : Fin (n-k) ≃ Fin (n+1-(k+1)) := finCongr (by omega)
        have e : B.submatrix (after hs) (after hs) =
            (A.submatrix (after hk) (after hk)).submatrix E E := by
          ext i j
          change A (after hs i).succ (after hs j).succ =
            A (after hk (E i)) (after hk (E j))
          congr 1 <;> apply Fin.ext <;> simp [E,after,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        rw [e,Matrix.det_submatrix_equiv_self]
        exact ht)
      rw [det_of_first A hr]
      exact mul_ne_zero hp hb

#print axioms det_nonzero_of_partial
end RectangularH3.SparsePeeling
