import SixOneActualCoreRoster

namespace RectangularH3.FirstAxes.SixOne

def d1ActualInCount (k s : ℕ) (g : Fin 6) : ℕ :=
  if g=0 then d1ActualPB k s 1 else if g=1 then d1ActualPA k s 2 else
  if g=2 then d1ActualPB k s 2 else if g=3 then d1ActualPA k s 0 else
  if g=4 then d1ActualPB k s 0 else d1ActualPA k s 1

def d1ActualThirdWidth (U : ℕ) (g : Fin 6) : ℕ :=
  U - (if g.val%2=0 then 1 else 0)

def d1ActualExteriorCount (k s : ℕ) (g : Fin 6) : ℕ :=
  2*(3*k+s) - (if g.val%2=0 then 1 else 0)

theorem d1ActualThirdWidth_of_removed {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (g : Fin 6) :
    2*(3*k+s)+U-1 -
      (d1ActualM k s g+d1ActualM k s (g+5)+d1ActualM k s (g+4)) =
      d1ActualThirdWidth U g := by
  rw [d1ActualRemovedCapacity hk hs]
  unfold d1ActualThirdWidth
  split_ifs <;> omega

theorem d1ActualExterior_capacity {k s : ℕ} (hk : 9 ≤ k) (s₀ g : Fin 6) :
    d1ActualK k s g ≤ d1ActualM k s s₀ := by
  have h (r : Fin 6) : d1ActualK k s r ≤ k+2 := by
    unfold d1ActualK d1EvenK
    split_ifs <;> omega
  unfold d1ActualM
  have hg := h g
  have hs := h s₀
  omega

/-- Actual per-receiver budget and the number of free exterior columns
needed after occupying the ordinary+derivative pairs. -/
theorem d1ActualReceiverColumnBudget {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (g : Fin 6) :
    let p := d1ActualInCount k s g
    let t := d1ActualK k s g * d1ActualThirdWidth U g
    let N := d1ActualExteriorCount k s g
    p ≤ N ∧ 2*p ≤ t ∧ t-2*p ≤ N-p := by
  have hkm : k-1 ≠ k := by omega
  have hS : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hS with rfl|rfl|rfl <;> rcases hU with rfl|rfl <;> fin_cases g <;>
    simp [d1ActualInCount,d1ActualK,d1ActualThirdWidth,d1ActualExteriorCount,
      d1ActualPA,d1ActualPB,d1EvenK,hkm] <;> omega

end RectangularH3.FirstAxes.SixOne
