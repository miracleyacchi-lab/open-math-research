import ShortEven
namespace RectangularH3.ShortJoint
noncomputable section
open scoped BigOperators Nat

def oddRank (k b : ℕ) := k*b + (b+1)/2

variable (step : ∀ {b k c : ℕ}, 2 ≤ b → c+2 = b+(2*k+1) →
    ComplexSpan (2*k+1) b c (oddRank k b) →
    ComplexSpan (2*(k+1)+1) b (c+2) (oddRank (k+1) b))
theorem odd_base : ComplexSpan 1 3 2 2 := by
  refine ⟨fun _ _ => 1,fun _ _ => 0,fun t l => if t=l then 1 else 0,?_⟩
  intro T
  refine ⟨fun _ _ => 0,fun t j => T 0 j t,fun _ _ => 0,?_⟩
  intro i j l
  have h : i = 0 := Subsingleton.elim _ _
  subst i
  simp [mul_ite,Fintype.sum_ite_eq']

theorem odd_three (k : ℕ) : ComplexSpan (2*k+1) 3 (2*k+2) (oddRank k 3) := by
  induction k with
  | zero => exact odd_base
  | succ k ih =>
    have h := step (b:=3) (by omega) (by omega) ih
    convert h using 1 <;> omega

theorem odd_rect (k v : ℕ) (hv : 1 ≤ v) :
    ComplexSpan (2*(k+1)+1) (2*v+1) (2*(k+v+1)) (oddRank (k+1) (2*v+1)) := by
  induction k with
  | zero =>
    have hr : oddRank v 3 = oddRank 1 (2*v+1) := by unfold oddRank; omega
    have h := transpose (odd_three step v)
    rw [hr] at h
    convert h using 1 <;> omega
  | succ k ih =>
    have h := step (b:=2*v+1) (by omega) (by omega) ih
    convert h using 1 <;> omega

theorem odd_diagonal {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hoa : Odd a) (hob : Odd b) (hc : c = L a b) : SpanAt a b c := by
  obtain ⟨i,hi⟩ := hoa
  obtain ⟨v,hv⟩ := hob
  let k := i-1
  have hA : a = 2*(k+1)+1 := by dsimp [k]; omega
  have hC : c = 2*(k+v+1) := by unfold L at hc; omega
  have hr : expected a b c = oddRank (k+1) (2*v+1) := by
    have hh : a+b+c-2 = 2*c := by unfold L at hc; omega
    have hv1 : (2*v+1+1)/2 = v+1 := by omega
    have he : a*b+1 = 2*oddRank (k+1) (2*v+1) := by
      rw [hA,hv,oddRank,hv1]
      ring
    have hd : 0 < a+b+c-2 := by omega
    unfold expected
    apply Nat.le_antisymm
    · apply (ceilDiv_le_iff_le_mul hd).mpr
      rw [hh,show 2*c*oddRank (k+1) (2*v+1) = (2*oddRank (k+1) (2*v+1))*c by ring,← he]
      exact Nat.mul_le_mul_right c (by omega)
    · by_contra! hh'
      have hl := (ceilDiv_le_iff_le_mul hd).mp (le_refl (a*b*c ⌈/⌉ (a+b+c-2)))
      have hnn : 2*(a*b*c ⌈/⌉ (a+b+c-2)) < a*b := by omega
      have hlt := Nat.mul_lt_mul_of_pos_right hnn (show 0<c by omega)
      rw [hh,show 2*c*(a*b*c ⌈/⌉ (2*c)) = (2*(a*b*c ⌈/⌉ (2*c)))*c by ring] at hl
      rw [hh] at hlt
      exact (not_lt_of_ge hl) hlt
  unfold SpanAt
  rw [hr,hA,hv,hC]
  exact odd_rect step k v (by omega)

theorem diagonal_all {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : c = L a b) :
    GridSpan a b c (expected a b c) := by
  rcases Nat.even_or_odd a with he | ho
  · exact diagonal_grid (by omega) (by omega) (Or.inl he) hc
  rcases Nat.even_or_odd b with he | ho'
  · exact diagonal_grid (by omega) (by omega) (Or.inr he) hc
  exact grid_of_complex (odd_diagonal step ha hb ho ho' hc)

end
end RectangularH3.ShortJoint
