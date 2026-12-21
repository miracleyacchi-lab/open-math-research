import BandD8TerminalNumeric1116
import BandD8WindowMatrix1104
import BandCarryAllIntroduced1104

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev Vars (dim : ℕ → ℕ) :=
  windowVars (c:=375) (f:=8) case3aD8Cap1104 dim 61

private def lastSlice : introduced (c:=375) case3aD8Cap1104 61 :=
  ⟨⟨374, by decide⟩, by decide +kernel⟩

/-- Archive column order: three old carry coordinates, then the eight
coordinates of newly introduced physical slice 374. -/
def terminalPack (dim : ℕ → ℕ) (h61 : dim 61 = 3) (x : Vars dim → F) (i : J) : F :=
  if h : i.val < 3 then x (.inl ⟨i.val, by omega⟩)
  else x (.inr (lastSlice, ⟨i.val-3, by have := i.isLt; omega⟩))

private theorem terminalPack_injective (dim : ℕ → ℕ) (h61 : dim 61 = 3) :
    Function.Injective (terminalPack dim h61) := by
  intro x y h
  funext u
  rcases u with i|⟨s,k⟩
  · have hi : i.val < 3 := by have := i.isLt; omega
    let j : J := ⟨i.val,by omega⟩
    have h0 : j.val < 3 := hi
    have he : (⟨j.val, by omega⟩ : Fin (dim 61)) = i := Fin.ext rfl
    simpa only [terminalPack, dif_pos h0, he] using congrFun h j
  · have hs : s = lastSlice := by
      apply Subtype.ext
      apply Fin.ext
      change s.val.val = 374
      have hl : 374 ≤ s.val.val := s.property.1
      have hu := s.val.isLt
      omega
    subst s
    let j : J := ⟨k.val+3,by have := k.isLt; omega⟩
    have hj : ¬ j.val < 3 := by change ¬ k.val+3 < 3; omega
    have he : (⟨j.val-3, by have := j.isLt; omega⟩ : Fin 8) = k :=
      Fin.ext (by change k.val+3-3 = k.val; omega)
    simpa only [terminalPack, dif_neg hj, he] using congrFun h j

private theorem terminalPack_zero (dim : ℕ → ℕ) (h61 : dim 61 = 3) :
    terminalPack dim h61 0 = 0 := by
  funext i
  unfold terminalPack
  split <;> rfl

/-- The literal final hKernel case, once the selected 121 numerical entries
are bound to the same N, fresh slices and accumulated carry B.
The input readback is deliberately not inferred from the external trace. -/
theorem terminal_step_of_readback
    (N : Matrix (Fin 13 × Fin 38) (Fin 57) F)
    (fresh : Fin 375 → Matrix (Fin 57) (Fin 8) F) (dim : ℕ → ℕ)
    (B : (j : ℕ) → Matrix
      (windowVars (c:=375) (f:=8) case3aD8Cap1104 dim j) (Fin (dim (j+1))) F)
    (h61 : dim 61 = 3)
    (read : ∀ (x : Vars dim → F) (i : J),
      case3aD8Test1104 N 61
        (bandPreRead1104 case3aD8Cap1104 dim 61 fresh
          (bandAllRead1104 case3aD8Cap1104 dim fresh B 61) x) (readRow i)
      = minor.mulVec (terminalPack dim h61 x) i)
    (x : Vars dim → F)
    (hx : case3aD8Test1104 N 61
        (bandPreRead1104 case3aD8Cap1104 dim 61 fresh
          (bandAllRead1104 case3aD8Cap1104 dim fresh B 61) x) = 0) :
    ∃ z, (B 61).mulVec z = x := by
  have hm : minor.mulVec (terminalPack dim h61 x) = 0 :=
    funext fun i => (read x i).symm.trans (congrFun hx (readRow i))
  have hz : x = 0 := terminalPack_injective dim h61
    ((minor_kernel_zero _ hm).trans (terminalPack_zero dim h61).symm)
  exact ⟨0, by rw [Matrix.mulVec_zero, hz]⟩

#print axioms terminal_step_of_readback
end RectangularH3.LowDeficit.BAND.D8Terminal
