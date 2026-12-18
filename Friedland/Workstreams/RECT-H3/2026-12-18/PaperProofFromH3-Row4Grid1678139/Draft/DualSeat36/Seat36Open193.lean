import PairedSeatFiniteOpen193
import Seat36BindClose188
import Seat36SharedPhysical188

namespace RectangularH3.SmallWide.Split188.Seat36
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.RepChart153 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split158
noncomputable section

abbrev V := Fin 722 × Fin 71

def middlePoly : Matrix (Fin 722) (Fin 71) (MvPolynomial V ℂ) :=
  Matrix.of fun i j => X (i,j)

abbrev middleVal (p : V → ℂ) : ListOf 722 71 := fun i j => p (i,j)

theorem eval_middlePoly (p : V → ℂ) :
    middlePoly.map (eval p) = Matrix.of (middleVal p) := by
  ext i j
  change eval p (X (i,j)) = p (i,j)
  exact eval_X _ _

def polySeat : Matrix (Fin 29) (Fin 29) (MvPolynomial V ℂ) :=
  twoTicketSeat middlePoly receiver er pure
    (ticket16.eval middlePoly) (ticket15.eval middlePoly) order

theorem eval_polySeat (p : V → ℂ) :
    polySeat.map (eval p) =
      twoTicketSeat (Matrix.of (middleVal p)) receiver er pure
        (ticket16.eval (Matrix.of (middleVal p))) (ticket15.eval (Matrix.of (middleVal p))) order := by
  rw [polySeat, twoTicketSeat_map, ticket16.eval_map, ticket15.eval_map, eval_middlePoly]

def successorPivotPoly {k : ℕ} (C : TicketChart 722 71 k) :
    Matrix (Fin C.s) (Fin C.s) (MvPolynomial V ℂ) :=
  pivotLeft (middlePoly.submatrix C.succ id) C.es

theorem eval_successorPivotPoly {k : ℕ}
    (C : TicketChart 722 71 k) (p : V → ℂ) :
    (successorPivotPoly C).map (eval p) = pivotLeft (labels (middleVal p) C.succ) C.es := by
  ext i j
  change eval p (X (C.succ i, C.es.symm (.inl j))) = p (C.succ i, C.es.symm (.inl j))
  exact eval_X _ _

abbrev sharedP : V → ℂ := fun i => sharedComplex i.1 i.2

private theorem sharedMiddle :
    Matrix.of (middleVal sharedP) = Raw.sharedY.map (Int.castRingHom ℂ) := rfl

theorem polySeat_local :
    ∃ p : V → ℂ, Function.Surjective ((polySeat.map (eval p)).mulVec) := by
  refine ⟨sharedP, ?_⟩
  rw [eval_polySeat, sharedMiddle]
  exact seat36_shared_surjective (F := ℂ)

theorem successor16_det_poly_ne :
    (successorPivotPoly ticket16).det ≠ 0 := by
  have h : ((successorPivotPoly ticket16).map (eval sharedP)).det ≠ 0 := by
    rw [eval_successorPivotPoly]
    exact shared_successor_pivot ticket16.succ ticket16.es RawSuccessor16.nonzero_pivot
  intro hz
  apply h
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero]

theorem successor15_det_poly_ne :
    (successorPivotPoly ticket15).det ≠ 0 := by
  have h : ((successorPivotPoly ticket15).map (eval sharedP)).det ≠ 0 := by
    rw [eval_successorPivotPoly]
    exact shared_successor_pivot ticket15.succ ticket15.es RawSuccessor15.nonzero_pivot
  intro hz
  apply h
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero]

/-- Assemble the full local rank and the four exact physical rows at
a single shared middle point satisfying any extra nonzero common
polynomial guard. The specialization used simply to witness rank
need not itself satisfy that guard. -/
theorem common_seat36_with_gate (G : MvPolynomial V ℂ) (hG : G ≠ 0) :
    ∃ p : V → ℂ, eval p G ≠ 0 ∧
      Function.Surjective ((polySeat.map (eval p)).mulVec) ∧
      ∀ z : ListOf 722 128,
        (∀ u : Fin 3,
          box (axis (1 : Fin 17)) (ticket16.eval (Matrix.of (middleVal p)) u)
            (z (lab roster 16 v16)) ∈ sameRaw roster next addr (middleVal p) z) ∧
        (∀ u : Fin 1,
          box (axis (1 : Fin 17)) (ticket15.eval (Matrix.of (middleVal p)) u)
            (z (lab roster 15 v15)) ∈ sameRaw roster next addr (middleVal p) z) := by
  let P16 := (successorPivotPoly ticket16).det
  let P15 := (successorPivotPoly ticket15).det
  have hpivot : (G * P16) * P15 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hG successor16_det_poly_ne) successor15_det_poly_ne
  obtain ⟨p,hp,hR⟩ := common_square_rank_and_gate (fun _ : Unit => polySeat)
    ((G * P16) * P15) hpivot (fun _ => polySeat_local)
  rw [map_mul, map_mul] at hp
  have hp16 : eval p P16 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have hp15 : eval p P15 ≠ 0 := right_ne_zero_of_mul hp
  have he16 : (pivotLeft (labels (middleVal p) ticket16.succ) ticket16.es).det ≠ 0 := by
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, eval_successorPivotPoly] at hp16
  have he15 : (pivotLeft (labels (middleVal p) ticket15.succ) ticket15.es).det ≠ 0 := by
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, eval_successorPivotPoly] at hp15
  exact ⟨p, left_ne_zero_of_mul (left_ne_zero_of_mul hp), hR (),
    fun z => ⟨physical16 (middleVal p) z he16, physical15 (middleVal p) z he15⟩⟩

#print axioms eval_polySeat
#print axioms common_seat36_with_gate
end
end RectangularH3.SmallWide.Split188.Seat36
