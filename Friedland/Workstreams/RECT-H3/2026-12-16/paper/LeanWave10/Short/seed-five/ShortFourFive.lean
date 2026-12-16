import ShortFive

namespace RectangularH3.G59
noncomputable section
open ShortPlateau

theorem short_four {b c : ℕ} (h : Strict 4 b c) (hc : c≤L 4 b) :
    GridSpan 4 b c (expected 4 b c) := by
  by_cases hdiag : c=L 4 b
  · exact ShortJoint.diagonal_all (by decide) (by have := h.ordered₁; omega) hdiag
  have hb := h.ordered₁
  have hb' := h.ordered₂
  have hC : c=b+1 := by unfold L at hc hdiag; omega
  rw [hC]
  apply short_of_direct_seeds (by decide) hb (by decide : 0<1) (by decide)
  intro e t he ht hs
  dsimp only
  have hz : firstTick (4*D 4 1*J 4 1) (2*e+J 4 1) (ShortPlateau.slope 4 e 1 t).toNat=0 := by
    unfold firstTick
    have hs' : 4≤(ShortPlateau.slope 4 e 1 t).toNat := by
      unfold ShortPlateau.slope at hs ⊢
      change 0 < 4*(t:ℤ)+4*1-2*4*(e:ℤ) at hs
      change 4 ≤ (4*(t:ℤ)+4*1-2*4*(e:ℤ)).toNat
      omega
    have hm : 12≤(2*e+J 4 1)*(ShortPlateau.slope 4 e 1 t).toNat := by
      calc
        12 = 3*4 := rfl
        _ ≤ (2*e+J 4 1)*(ShortPlateau.slope 4 e 1 t).toNat :=
          Nat.mul_le_mul (by change 3≤2*e+3; omega) hs'
    have hzero : 4*D 4 1*J 4 1-(2*e+J 4 1)*(ShortPlateau.slope 4 e 1 t).toNat=0 :=
      Nat.sub_eq_zero_of_le hm
    rw [hzero]
    simp
  rw [hz]
  intro _
  have he4 : 4≤e := by omega
  have hS : Strict 4 e (e+1) := short_strict_of_gap (by decide) he4 (by decide) (by decide)
  simpa using complex_of_grid (grid_through_eight 4 e (e+1) hS (by omega))

#print axioms short_four
end
end RectangularH3.G59
