import SplitReceiver39_164

namespace RectangularH3.SmallWide.Split164
open Matrix MvPolynomial Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split162.Pilot
open RectangularH3.SmallWide.Split164.Pilot2527
noncomputable section

/-- At one raw middle point the seat-labeled 27×39 projected receiver is
spanned by all 1053 columns. This statement concerns the computed
projected rows; the physical-origin membership of every row is separate. -/
theorem receiver0_projected_full :
    ∃ E₁ E₂ E D, ∀ den : RectangularH3.SmallWide.Split162.Pilot.P, den ≠ 0 →
      ∃ p : RawVar 593 66 → ℂ, eval p den ≠ 0 ∧
        span ℂ (Set.range (fun j : Seat39 × Fin 27 =>
          pair (((receiver39 E₁ E₂ E D j.1).map (eval p)).col j.2)
            (axis (seatLabel39 j.1)))) = ⊤ := by
  obtain ⟨E₁,E₂,E,D,H⟩ := receiver39_common_middle
  refine ⟨E₁,E₂,E,D,fun den hd => ?_⟩
  obtain ⟨p,hp,h⟩ := H den hd
  exact ⟨p,hp,projected_receiver39 (fun j => (receiver39 E₁ E₂ E D j).map (eval p)) h⟩

#print axioms receiver0_projected_full
end
end RectangularH3.SmallWide.Split164
