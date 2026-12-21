import BandD8WindowMatrix1104
import BandCarryAllIntroduced1104

namespace RectangularH3.LowDeficit.BAND

open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev F := ZMod 1009
private abbrev cap := case3aD8Cap1104
private abbrev Slice := Fin 375
private abbrev Fresh := Slice → Matrix (Fin 57) (Fin 8) F
private abbrev Vars (dim : ℕ → ℕ) (j : ℕ) := windowVars (c:=375) (f:=8) cap dim j
private abbrev Banks (dim : ℕ → ℕ) :=
  (j : ℕ) → Matrix (Vars dim j) (Fin (dim (j+1))) F

/-- The lag-zero window has at most one old visible slice. When it has
one, that slice was first introduced immediately in the preceding window. -/
theorem case3aD8_visible_old_slice1139 (j : ℕ) (i : Slice)
    (hlo : (j+1)*49/8 ≤ i.val) (hold : i.val < cap (j+1)) :
    i.val = (j+1)*49/8 ∧ cap j ≤ i.val := by
  have hu : i.val < (((j+1)*49+7)/8) :=
    lt_of_lt_of_le hold (min_le_right _ _)
  have hl : cap j ≤ (j+1)*49/8 :=
    (min_le_right _ _).trans (by omega)
  exact ⟨by omega, hl.trans hlo⟩

/-- Axis-N coordinates of a formerly fresh slice: the old carry on this
slice is the fresh basis times precisely its own eight rows of the previous
kernel bank. No earlier kernel bank is loaded to perform this readback. -/
noncomputable def case3aD8_previousFreshMap1139
    (dim : ℕ → ℕ) (fresh : Fresh) (B : Banks dim) (j : ℕ) (i : Slice)
    (hl : cap j ≤ i.val) (hu : i.val < cap (j+1)) :
    Matrix (Fin 57) (Fin (dim (j+1))) F :=
  fresh i * (B j).submatrix (fun k => Sum.inr (⟨i,hl,hu⟩,k)) id

theorem case3aD8_read_previous_fresh1139
    (dim : ℕ → ℕ) (fresh : Fresh) (B : Banks dim) (j : ℕ) (i : Slice)
    (hl : cap j ≤ i.val) (hu : i.val < cap (j+1))
    (x : Fin (dim (j+1)) → F) :
    bandAllRead1104 cap dim fresh B (j+1) x i =
      (case3aD8_previousFreshMap1139 dim fresh B j i hl hu).mulVec x := by
  rw [bandAllRead1104, bandPreRead1104, dif_neg (not_lt.mpr hl), dif_pos hu,
    case3aD8_previousFreshMap1139, ← Matrix.mulVec_mulVec]
  rfl

/-- Only the previous kernel bank, not the accumulated carry recursion,
is needed for non-initial D8 window checks. The readout outside the support
may be zero here, not in the global solution representation. -/
noncomputable def case3aD8_local_read1139
    (dim : ℕ → ℕ) (fresh : Fresh) (B : Banks dim) (j : ℕ)
    (x : Vars dim (j+1) → F) (i : Slice) : Fin 57 → F :=
  if hs : (j+1)*49/8 ≤ i.val ∧ i.val < cap (j+2) then
    if ho : i.val < cap (j+1) then
      (case3aD8_previousFreshMap1139 dim fresh B j i
        (case3aD8_visible_old_slice1139 j i hs.1 ho).2 ho).mulVec (x ∘ Sum.inl)
    else
      (fresh i).mulVec fun k => x (.inr (⟨i,Nat.le_of_not_gt ho,hs.2⟩,k))
  else 0

theorem case3aD8_local_read_on_support1139
    (dim : ℕ → ℕ) (fresh : Fresh) (B : Banks dim) (j : ℕ)
    (x : Vars dim (j+1) → F) (i : Slice)
    (hs : (j+1)*49/8 ≤ i.val ∧ i.val < cap (j+2)) :
    bandPreRead1104 cap dim (j+1) fresh (bandAllRead1104 cap dim fresh B (j+1)) x i =
      case3aD8_local_read1139 dim fresh B j x i := by
  unfold case3aD8_local_read1139
  rw [dif_pos hs, bandPreRead1104]
  by_cases ho : i.val < cap (j+1)
  · rw [dif_pos ho, dif_pos ho]
    exact case3aD8_read_previous_fresh1139 dim fresh B j i
      (case3aD8_visible_old_slice1139 j i hs.1 ho).2 ho _
  · rw [dif_neg ho, dif_neg ho, dif_pos hs.2]

/-- Exact replacement for the original physical test, in the original
same-pair chart N. Valid for all 61 non-initial windows, not only the final
selected 11-by-11 minor. Past retired slices are not deleted from the
global transport theorem. -/
theorem case3aD8Test_of_local_read1139
    (N : Matrix (Fin 13 × Fin 38) (Fin 57) F)
    (dim : ℕ → ℕ) (fresh : Fresh) (B : Banks dim) (j : ℕ)
    (x : Vars dim (j+1) → F) :
    case3aD8Test1104 N (j+1)
      (bandPreRead1104 cap dim (j+1) fresh (bandAllRead1104 cap dim fresh B (j+1)) x) =
    case3aD8Test1104 N (j+1) (case3aD8_local_read1139 dim fresh B j x) := by
  unfold case3aD8Test1104
  by_cases hj : j+1 < 62
  · rw [dif_pos hj, dif_pos hj]
    apply congrArg (Matrix.mulVec _)
    funext k
    apply Finset.sum_congr rfl
    intro i _
    by_cases hs : (j+1)*49/8 ≤ i.val ∧ i.val < cap (j+2)
    · rw [case3aD8_local_read_on_support1139 dim fresh B j x i hs]
    · have hz : case3aD8WindowWeight1104 ⟨j+1,hj⟩ i = 0 := by
        unfold case3aD8WindowWeight1104
        exact if_neg hs
      rw [hz, zero_mul, zero_mul]
  · rw [dif_neg hj, dif_neg hj]

#print axioms case3aD8_visible_old_slice1139
#print axioms case3aD8_read_previous_fresh1139
#print axioms case3aD8_local_read_on_support1139
#print axioms case3aD8Test_of_local_read1139
end RectangularH3.LowDeficit.BAND
