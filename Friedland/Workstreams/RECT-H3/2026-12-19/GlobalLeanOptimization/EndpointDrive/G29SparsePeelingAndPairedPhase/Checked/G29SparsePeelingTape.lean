import G29SparsePeeling
import Mathlib.Data.Real.Basic

namespace RectangularH3.SparsePeeling

structure Edge (n : ℕ) where
  row : Fin n
  col : Fin n
  coeff : ℤ

def Edge.check {n : ℕ} (rowFirst : Fin n → Bool) (e : Edge n) : Bool :=
  if e.row < e.col then !rowFirst e.row
  else if e.col < e.row then rowFirst e.col else false

def atom {K : Type*} [Ring K] {n : ℕ} (i j : Fin n) (e : Edge n) : K :=
  if e.row = i ∧ e.col = j then e.coeff else 0

def tapeMatrix {K : Type*} [Ring K] {n : ℕ} (d : Fin n → ℤ) (es : List (Edge n)) :
    Matrix (Fin n) (Fin n) K := fun i j =>
  (if i = j then (d i : K) else 0) + (es.map (atom i j)).sum

private theorem edge_sound {n : ℕ} (rowFirst : Fin n → Bool) (e : Edge n)
    (h : e.check rowFirst = true) :
    e.row ≠ e.col ∧ permitted rowFirst e.row e.col := by
  unfold Edge.check at h
  unfold permitted
  split at h
  · rename_i hlt
    exact ⟨ne_of_lt hlt, fun _ => by simpa using h, fun hgt => (lt_asymm hlt hgt).elim⟩
  · rename_i hnl
    split at h
    · rename_i hgt
      exact ⟨ne_of_gt hgt, fun hlt => (hnl hlt).elim, fun _ => h⟩
    · contradiction

private theorem sum_zero_of_all_zero {K : Type*} [AddMonoid K] {α : Type*}
    (f : α → K) (l : List α) (h : ∀ e ∈ l, f e = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun e he => h e (by simp [he])), add_zero]

theorem tape_bijective {K : Type*} [Field K] {n : ℕ}
    (rowFirst : Fin n → Bool) (d : Fin n → ℤ) (es : List (Edge n))
    (hd : (List.finRange n).all (fun i => decide (d i = 1 ∨ d i = -1)) = true)
    (he : es.all (Edge.check rowFirst) = true) :
    Function.Bijective (tapeMatrix (K := K) d es).mulVec := by
  apply bijective _ rowFirst
  · intro i j hij
    by_contra hf
    have hn : i ≠ j := by
      intro hh
      subst j
      apply hf
      exact ⟨fun hi => (lt_irrefl _ hi).elim, fun hi => (lt_irrefl _ hi).elim⟩
    apply hij
    simp only [tapeMatrix, hn, if_false, zero_add]
    apply sum_zero_of_all_zero
    intro e hh
    unfold atom
    split
    · rename_i hl
      have hp := (edge_sound rowFirst e (List.all_eq_true.mp he e hh)).2
      exact (hf (by simpa [hl.1, hl.2] using hp)).elim
    · rfl
  · intro i hi
    have heq : (es.map (atom (K := K) i i)).sum = 0 := by
      apply sum_zero_of_all_zero
      intro e hh
      unfold atom
      split
      · rename_i hl
        exact ((edge_sound rowFirst e (List.all_eq_true.mp he e hh)).1
          (hl.1.trans hl.2.symm)).elim
      · rfl
    simp only [tapeMatrix, heq, add_zero] at hi
    have hup := of_decide_eq_true (List.all_eq_true.mp hd i (by simp))
    rcases hup with h | h <;> simp [h] at hi

#print axioms tape_bijective
end RectangularH3.SparsePeeling
