import BinOpen28

/-! Bin widths in the full-row layout m, without a divisibility cut.
An unused boundary column may be assigned coefficient zero. -/
namespace RectangularH3.Four.Bins
noncomputable section
open scoped BigOperators
variable {k l m d : ℕ}

def cut (k l m j : ℕ) := min k (start m l j)
def width (k l m j : ℕ) :=
  min k (start m l (j+1)+1) - cut k l m j

theorem start_mono (m l : ℕ) : Monotone (start m l) := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem width_step (k l m j : ℕ) :
    width k l m j + cut k l m j ≤ cut k l m (j+1)+1 := by
  have := start_mono m l (show j≤j+1 by omega)
  unfold width cut
  omega

theorem width_end (k l m j : ℕ) :
    width k l m j + cut k l m j ≤ k := by
  unfold width cut
  omega

theorem sum_partial (k l m d : ℕ) :
    ∑ j ∈ Finset.range d, width k l m j ≤ cut k l m d + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have := width_step k l m d
    omega

theorem width_total (k l m d : ℕ) :
    ∑ j : Fin (d+1), width k l m j.val ≤ k+d := by
  rw [Fin.sum_univ_eq_sum_range,Finset.sum_range_succ]
  have := sum_partial k l m d
  have := width_end k l m d
  omega

theorem width_pos {j : ℕ} (hl : 0<l) (h : j*m<k*l) : 0<width k l m j := by
  have hx : start m l j<k := (Nat.div_lt_iff_lt_mul hl).mpr h
  have := start_mono m l (show j≤j+1 by omega)
  unfold width cut
  omega

theorem deg_bound {j : ℕ} {p : Fin k} (ht : Touch m l j p) (hm : 0<m) :
    degree m l j p < width k l m j := by
  have ha := starts_before p j ht
  obtain ⟨i,hi⟩ := ht
  have h0 : pos (p,i)<(j+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
  have h1 : p.val≤start m l (j+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt i.isLt)).mpr
    rw [mul_comm]
    exact (Nat.le_add_right _ _).trans h0.le
  unfold degree width cut
  omega

def derivWidth (k l m : ℕ) (j : Fin d) := width k l m (j.val+2)
def free (b k l m d : ℕ) := b - ∑ j : Fin d, derivWidth k l m j

theorem reserve {b : ℕ}
    (hl : 0<l) (h : m<k*l) (hb : b=k+d) :
    width k l m 0 ≤ free b k l m d ∧ width k l m 1 ≤ free b k l m d ∧
    free b k l m d + (∑ j : Fin d, derivWidth k l m j) = b := by
  have h₀ := width_pos (m:=m) (k:=k) (j:=0) hl (by omega)
  have h₁ := width_pos (m:=m) (k:=k) (j:=1) hl (by simpa using h)
  have H := width_total k l m (d+1)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at H
  change width k l m 0 + (width k l m 1 + ∑ j : Fin d, derivWidth k l m j) ≤ _ at H
  unfold free
  omega

def coeff (j : ℕ) (p : Fin k) (s : Fin (width k l m j)) : ℂ :=
  if s.val=degree m l j p then hit m l j p else 0

theorem coefficient_eval (hm : 0<m) (j : ℕ) (p : Fin k) (z : ℂ) :
    ∑ s : Fin (width k l m j), coeff j p s * z ^ s.val =
      hit m l j p * z ^ degree m l j p := by
  classical
  by_cases h : Touch m l j p
  · let i : Fin (width k l m j) := ⟨degree m l j p,deg_bound h hm⟩
    rw [Finset.sum_eq_single i]
    · rw [coeff,if_pos rfl]
    · intro t _ ht
      rw [coeff,if_neg (fun e => ht (Fin.ext e)),zero_mul]
    · simp
  · simp [coeff,hit,h]

#print axioms width_total
#print axioms reserve
#print axioms coefficient_eval
end
end RectangularH3.Four.Bins
