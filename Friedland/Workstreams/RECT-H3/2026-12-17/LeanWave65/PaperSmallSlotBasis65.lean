import PaperSmallSlotJoint65
import PaperSmallSlotCoeff65
open scoped Polynomial BigOperators
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.PaperArc65
set_option maxRecDepth 8192

def seedMat : Matrix JS JS ℂ := rawBasis.map (Int.castRingHom ℂ)
theorem seedRow (i : Fin 26) :
    seedFrame (Pi.single i 1,0)=seedMat.row (Sum.inl i) := by
  rw [seedFrame,pairFrame_apply]
  have h : Sum.elim (Pi.single i (1:ℂ)) (0 : SlotC)=Pi.single (Sum.inl i) 1 := by
    funext j
    rcases j with j|j <;> simp [Pi.single_apply]
  rw [h,Matrix.single_one_vecMul]
  rfl

theorem markedRow (i : Fin 6) : markedPoint i=seedMat.row (Sum.inl (Fin.castAdd 20 i)) :=
  seedRow _
theorem moved_zero (j : Fin 20) : movedPoint j 0=seedPoint j := by
  simp [movedPoint,moveDirection,crossTerm_zero]

noncomputable def liveBasis (v : Moves) : Matrix JS JS ℂ :=
  fun i k => match i with
  | Sum.inl r => Fin.addCases
    (fun a : Fin 6 => seedMat (Sum.inl (Fin.castAdd 20 a)) k)
    (fun j : Fin 20 => movedPoint j (v j) k) r
  | Sum.inr a => seedMat (Sum.inr a) k

theorem liveBasis_origin : liveBasis 0=seedMat := by
  ext i k
  rcases i with i|i
  · refine Fin.addCases (m:=6) (n:=20) ?_ ?_ i
    · intro a
      simp [liveBasis]
    · intro j
      simp only [liveBasis,Fin.addCases_right,Pi.zero_apply,moved_zero]
      exact congrFun (seedRow (moveLabel j)) k
  · rfl

noncomputable def rowArc (w : Moves) (j : Fin 20) (k : JS) : ℂ[X] :=
  Polynomial.C (seedPoint j k)+Polynomial.X*Polynomial.C (moveDirection j (w j) k)+
    Polynomial.X^2*Polynomial.C (crossTerm (w j) k)
theorem rowArc_eval (w : Moves) (j : Fin 20) (k : JS) (t : ℂ) :
    (rowArc w j k).eval t=movedPoint j ((t • w) j) k := by
  simp [rowArc,movedPoint,direction_scale,cross_scale,smul_eq_mul]
  ring

noncomputable def arcBasis (w : Moves) : Matrix JS JS ℂ[X] :=
  fun i k => match i with
  | Sum.inl r => Fin.addCases
    (fun a : Fin 6 => Polynomial.C (seedMat (Sum.inl (Fin.castAdd 20 a)) k))
    (fun j : Fin 20 => rowArc w j k) r
  | Sum.inr a => Polynomial.C (seedMat (Sum.inr a) k)
theorem arcBasis_eval (w : Moves) (t : ℂ) : evalM t (arcBasis w)=liveBasis (t • w) := by
  ext i k
  change (arcBasis w i k).eval t=liveBasis (t • w) i k
  rcases i with i|i
  · refine Fin.addCases (m:=6) (n:=20) ?_ ?_ i
    · intro a
      simp [arcBasis,liveBasis]
    · intro j
      simp only [arcBasis,liveBasis,Fin.addCases_right,rowArc_eval]
  · simp [arcBasis,liveBasis]

#print axioms markedRow
#print axioms liveBasis_origin
#print axioms arcBasis_eval
end RectangularH3.Paper.SmallSeam
