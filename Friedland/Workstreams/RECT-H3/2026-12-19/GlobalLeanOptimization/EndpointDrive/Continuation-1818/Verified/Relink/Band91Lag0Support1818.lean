import Band91LiteralFront1741

namespace RectangularH3.LowDeficit.BAND

def band91WinDonor1818 (w : Fin 42) : Fin 134 :=
  ⟨91+w.val,by have := w.isLt; omega⟩

/-- Exact floor/ceiling block boundaries of this fixed BAND construction. -/
theorem band91_lag0_window_in_block1818 : ∀ w : Fin 42,
    24*(w.val/11) ≤ raw91seed1.winStart w.val ∧
    raw91seed1.winEnd w.val ≤ 24*(w.val/11+1) := by
  decide +kernel

theorem band91_lag0_four_resets1818 :
    raw91seed1.winEnd 10 = 24 ∧ raw91seed1.winStart 11 = 24 ∧
    raw91seed1.winEnd 21 = 48 ∧ raw91seed1.winStart 22 = 48 ∧
    raw91seed1.winEnd 32 = 72 ∧ raw91seed1.winStart 33 = 72 ∧
    raw91seed1.winEnd 41 = 91 := by
  decide +kernel

theorem band91_lag0_coordZ_off_block1818 (w : Fin 42) (k : Fin 91)
    (ho : k.val < 24*(w.val/11) ∨ 24*(w.val/11+1) ≤ k.val) :
    raw91seed1.coordZ (band91WinDonor1818 w) k = 0 := by
  obtain ⟨hlt,hgt⟩ := band91_lag0_window_in_block1818 w
  have hge : ¬ 91+w.val < raw91seed1.c := by change ¬ 91+w.val < 91; omega
  have hidx : 91+w.val-raw91seed1.c = w.val := by change 91+w.val-91 = w.val; omega
  have hw : w.val < raw91seed1.windowCount := w.isLt
  have hh : ¬ (raw91seed1.winStart w.val ≤ k.val ∧ k.val < raw91seed1.winEnd w.val) := by
    intro h
    rcases ho with h₁|h₂ <;> omega
  simp only [EndpointInput.coordZ,band91WinDonor1818,hge,if_false,hidx,hw,if_true,hh]

/-- Distinct blocks cannot interact through the actual third coordinate. -/
theorem band91_lag0_coordZ_cross_block_zero1818 (w : Fin 42) (k : Fin 91)
    (hne : k.val/24 ≠ w.val/11) :
    raw91seed1.coordZ (band91WinDonor1818 w) k = 0 := by
  apply band91_lag0_coordZ_off_block1818
  omega

#print axioms band91_lag0_window_in_block1818
#print axioms band91_lag0_four_resets1818
#print axioms band91_lag0_coordZ_cross_block_zero1818
end RectangularH3.LowDeficit.BAND
