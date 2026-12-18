import Seat37AllColumnOrigin194
import Seat36AllColumnOrigin193

namespace RectangularH3.SmallWide.Split188.Seat37
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Paired186
noncomputable section

/-- Join both overlap seats without claiming ranks for the other 42. -/
theorem both_on_one_actual_chart (F : MidFrames 71 mass)
    (nf : ∀ g, next g ≠ g) (G : MvPolynomial V ℂ) (hG : G ≠ 0) :
    ∃ p : V → ℂ, eval p G ≠ 0 ∧
      Function.Surjective (Seat36.polySeat.map (eval p)).mulVec ∧
      Function.Surjective (polySeat.map (eval p)).mulVec ∧
      ∀ (z : ListOf 722 128) (i : Fin 29),
        box (axis (1 : Fin 17)) (Seat36.originalMiddle (middleVal p) i) (z (Seat36.originalThird i)) ∈
          sameRaw roster next addr (middleVal p) z ∧
        box (axis (1 : Fin 17)) (originalMiddle (middleVal p) i) (z (originalThird i)) ∈
          sameRaw roster next addr (middleVal p) z := by
  obtain ⟨D,hD,hguard⟩ := middle_chart_gate roster next nf F
  obtain ⟨p,hp,h36,h37,h16,h15⟩ := both_overlap_seats_on_common (G*D) (mul_ne_zero hG hD)
  rw [map_mul] at hp
  obtain ⟨hH,hP⟩ := hguard p (right_ne_zero_of_mul hp)
  refine ⟨p,left_ne_zero_of_mul hp,h36,h37,?_⟩
  intro z i
  exact ⟨Seat36.all_original_columns (middleVal p) z (middleChart roster F p) hH hP h16 h15 i,
    all_original_columns (middleVal p) z (middleChart roster F p) hH hP h16 h15 i⟩
#print axioms both_on_one_actual_chart
end
end RectangularH3.SmallWide.Split188.Seat37
