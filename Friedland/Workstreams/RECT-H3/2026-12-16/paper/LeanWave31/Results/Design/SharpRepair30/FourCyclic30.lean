import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic

open scoped Fin.NatCast
namespace RectangularH3.ShortPencil.Steiner.Directed.Four
abbrev size (n : ℕ) := 4*(n+1)+3
instance (n : ℕ) : NeZero (size n) := ⟨by unfold size; omega⟩
variable {n : ℕ}
abbrev Point (n : ℕ) := Fin (size n)

def move (i : Point n) (d : ℕ) : Point n := i + (d : Fin (size n))

theorem move_add (i : Point n) (k d : ℕ) : move (move i k) d=move i (k+d) := by
  simp only [move,Nat.cast_add,add_assoc]

@[simp] theorem move_zero (i : Point n) : move i 0=i := by simp [move]
@[simp] theorem move_period (i : Point n) : move i (size n)=i := by simp [move]

theorem move_ne (i : Point n) {a b : ℕ} (h : a<b) (hb : b<size n) : move i a≠move i b := by
  intro he
  have H := congrArg Fin.val (add_left_cancel (a:=i) he)
  rw [Fin.val_cast_of_lt (h.trans hb),Fin.val_cast_of_lt hb] at H
  omega

theorem stay_ne (i : Point n) {d : ℕ} (h : 0<d) (hd : d<size n) : i≠move i d := by
  simpa only [move_zero] using move_ne i h hd

theorem start_shift (i : Point n) (d : ℕ) : ∃ j, i=move j d := by
  exact ⟨i-(d : Fin (size n)),(sub_add_cancel _ _).symm⟩

theorem shifted {i j : Point n} (hne : i≠j) :
    ∃ k : ℕ, 0<k ∧ k<size n ∧ j=move i k := by
  have h : j=move i (j-i).val := by rw [move,Fin.cast_val_eq_self,add_sub_cancel]
  refine ⟨(j-i).val,?_,(j-i).isLt,h⟩
  by_contra! hn
  rw [show (j-i).val=0 by omega,move_zero] at h
  exact hne h.symm

/-- Translate signed 2×2 blocks for the consecutive differences
1..4(n+1).  No finite checking of each order is involved. -/
theorem cover_intervals (P : Point n → Point n → Prop)
    (blocks : ∀ i (k : Fin (n+1)),
      (P i (move i (4*k.val+2)) ∧ P (move i 1) (move i (4*k.val+4))) ∧
      (P i (move i (4*k.val+4)) ∧ P (move i 1) (move i (4*k.val+2)))) :
    ∀ i d, 0<d → d≤4*(n+1) → P i (move i d) := by
  intro i d hd hD
  let k : Fin (n+1) := ⟨(d-1)/4,by omega⟩
  have h : k.val=(d-1)/4 := rfl
  obtain ⟨j,hj⟩ := start_shift i 1
  rcases (show d=4*k.val+1 ∨ d=4*k.val+2 ∨ d=4*k.val+3 ∨ d=4*k.val+4 by omega)
      with h1|h2|h3|h4
  · rw [hj,move_add,show 1+d=4*k.val+2 by omega]
    exact (blocks j k).2.2
  · rw [h2]; exact (blocks i k).1.1
  · rw [hj,move_add,show 1+d=4*k.val+4 by omega]
    exact (blocks j k).1.2
  · rw [h4]; exact (blocks i k).2.1

theorem cover_all (P : Point n → Point n → Prop) (diag : ∀ i, P i i)
    (front : ∀ i d, 0<d → d≤4*(n+1) → P i (move i d))
    (last : ∀ i, P i (move i (4*(n+1)+1)) ∧ P (move i 2) (move i 1)) :
    ∀ i j, P i j := by
  intro i j
  by_cases h : i=j
  · subst j; exact diag _
  obtain ⟨d,hd,hd',heq⟩ := shifted h
  rw [heq]
  unfold size at hd'
  by_cases hl : d≤4*(n+1)
  · exact front i d hd hl
  rcases (show d=4*(n+1)+1 ∨ d=4*(n+1)+2 by omega) with h1|h2
  · rw [h1]; exact (last i).1
  · obtain ⟨u,hu⟩ := start_shift i 2
    rw [hu,move_add,show 2+d=size n+1 by unfold size; omega,←move_add,move_period]
    exact (last u).2

#print axioms cover_intervals
#print axioms cover_all
end RectangularH3.ShortPencil.Steiner.Directed.Four
