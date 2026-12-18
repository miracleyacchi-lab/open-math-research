import Seat37SharedRank194
import Seat36Open193

namespace RectangularH3.SmallWide.Split188.Seat37
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153
noncomputable section

abbrev V := Seat36.V
abbrev middleVal := Seat36.middleVal

def polySeat : Matrix (Fin 29) (Fin 29) (MvPolynomial V ℂ) :=
  twoTicketSeat Seat36.middlePoly Seat36.receiver Seat36.er pure
    (ticket16.eval Seat36.middlePoly) (ticket15.eval Seat36.middlePoly) order

theorem eval_polySeat (p : V → ℂ) :
    polySeat.map (eval p) = twoTicketSeat (Matrix.of (middleVal p)) Seat36.receiver Seat36.er pure
      (ticket16.eval (Matrix.of (middleVal p))) (ticket15.eval (Matrix.of (middleVal p))) order := by
  rw [polySeat, twoTicketSeat_map, ticket16.eval_map, ticket15.eval_map, Seat36.eval_middlePoly]

theorem polySeat_local :
    ∃ p : V → ℂ, Function.Surjective (polySeat.map (eval p)).mulVec := by
  let p : V → ℂ := fun i => (sharedY.map (Int.castRingHom ℂ)) i.1 i.2
  refine ⟨p,?_⟩
  rw [eval_polySeat]
  exact shared_rank (F:=ℂ)

/-- The two overlapping seats have independently witnessed rank
polynomials but one common evaluation with the two shared actual
successor charts and any additional chart guard. -/
theorem both_overlap_seats_on_common (G : MvPolynomial V ℂ) (hG : G ≠ 0) :
    ∃ p : V → ℂ, eval p G ≠ 0 ∧
      Function.Surjective (Seat36.polySeat.map (eval p)).mulVec ∧
      Function.Surjective (polySeat.map (eval p)).mulVec ∧
      (pivotLeft (labels (middleVal p) ticket16.succ) ticket16.es).det ≠ 0 ∧
      (pivotLeft (labels (middleVal p) ticket15.succ) ticket15.es).det ≠ 0 := by
  let M : Fin 2 → Matrix (Fin 29) (Fin 29) (MvPolynomial V ℂ) :=
    fun i => if i = 0 then Seat36.polySeat else polySeat
  let P₁ := (Seat36.successorPivotPoly Seat36.ticket16).det
  let P₂ := (Seat36.successorPivotPoly Seat36.ticket15).det
  have hg : (G*P₁)*P₂ ≠ 0 := mul_ne_zero
    (mul_ne_zero hG Seat36.successor16_det_poly_ne) Seat36.successor15_det_poly_ne
  have hM (i : Fin 2) : ∃ p : V → ℂ, Function.Surjective ((M i).map (eval p)).mulVec := by
    fin_cases i
    · exact Seat36.polySeat_local
    · exact polySeat_local
  obtain ⟨p,hp,hr⟩ := common_square_rank_and_gate M ((G*P₁)*P₂) hg hM
  rw [map_mul,map_mul] at hp
  have h1 : eval p P₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have h2 : eval p P₂ ≠ 0 := right_ne_zero_of_mul hp
  have hh1 : (pivotLeft (labels (middleVal p) Seat36.ticket16.succ) Seat36.ticket16.es).det ≠ 0 := by
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, Seat36.eval_successorPivotPoly] at h1
  have hh2 : (pivotLeft (labels (middleVal p) Seat36.ticket15.succ) Seat36.ticket15.es).det ≠ 0 := by
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, Seat36.eval_successorPivotPoly] at h2
  exact ⟨p,left_ne_zero_of_mul (left_ne_zero_of_mul hp),hr 0,hr 1,hh1,hh2⟩

#print axioms polySeat_local
#print axioms both_overlap_seats_on_common
end
end RectangularH3.SmallWide.Split188.Seat37
