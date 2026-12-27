import U2TheActualOriginalSparse696MarkTableAllSevenOriginalGaleRowsAndTheThreeTrueRemainingReceiverLinesInTheFixedField1009Dec27ExactFinCastR2
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open Matrix
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
def actualLateEdgeWords : Array Nat:=#[534693194027458428393221583734262399907909539571,711738194429460744646207210781316267519445753710,102297575146]
def actualEarlyLeftWords : Array Nat:=#[80160692018824122794776928394300231546870565,394486934094015373862312938491946711995325559,717988036]
def earlierProjected (j:Fin 3) : Matrix (Fin 4) (Fin 3) K:=fun i c=>
 (digit696 (![(earlyProjected0),(earlyProjected1),(earlyProjected2)] j) (3*i.val+c.val):K)
def actualLateProjected (j:Fin 3) : Matrix (Fin 4) (Fin 3) K:=fun i c=>
 (digit696 actualLateEdgeWords (12*j.val+3*i.val+c.val):K)
def realLeft (j:Fin 3) : Matrix (Fin 1) (Fin 4) K:=fun _ i=>
 (digit696 (![(remainingLine0),(remainingLine1),(remainingLine2)] j) i.val:K)
def realEarlyInverse (j:Fin 3) : Matrix (Fin 3) (Fin 4) K:=fun c i=>
 (digit696 actualEarlyLeftWords (12*j.val+4*c.val+i.val):K)
def oneTerminal (j:Fin 3) : Matrix (Fin 1) (Fin 3) K:=fun _ c=>terminal j c
theorem all_six_real_postquotient_edges_certify_the_three_original_left_rows_and_three_actual_left_inverses_at_the_prescribed_696_marks_dec27 (j:Fin 3):
 realLeft j * earlierProjected j=0 ∧ realLeft j * actualLateProjected j=oneTerminal j ∧
 realEarlyInverse j * earlierProjected j=1:=by
 have h₁:∀(j:Fin 3)(i:Fin 1)(t:Fin 3),(realLeft j*earlierProjected j) i t=0:=by decide +kernel
 have h₂:∀(j:Fin 3)(i:Fin 1)(t:Fin 3),(realLeft j*actualLateProjected j) i t=oneTerminal j i t:=by
  intro j i t
  fin_cases j <;> fin_cases i <;> fin_cases t <;> apply Fin.ext <;> decide +kernel
 have h₃:∀(j:Fin 3)(i t:Fin 3),(realEarlyInverse j*earlierProjected j) i t=(1:Matrix (Fin 3) (Fin 3) K) i t:=by
  intro j i t
  fin_cases j <;> fin_cases i <;> fin_cases t <;> apply Fin.ext <;> decide +kernel
 exact ⟨Matrix.ext (h₁ j),Matrix.ext (h₂ j),Matrix.ext (h₃ j)⟩
/-- The numerical six-edge structure is now an actual statement on arbitrary
vectors over the same native ZMod 1009. Only the physical reduction to
these exact coordinates is external to the statement, not the joint rank. -/
theorem the_three_native_matched_senders_and_the_true_last_sender_at_the_prescribed_696_marking_leave_no_joint_vector_in_their_six_actual_postquotient_equations_dec27
 (z:Fin 3→Fin 3→K)(w:Fin 3→K)
 (h:∀j,earlierProjected j *ᵥ z j + actualLateProjected j *ᵥ w=0):
 w=0 ∧ ∀j,z j=0:=by
 have rows:terminal *ᵥ w=0:=by
  funext j
  obtain ⟨he,hl,_⟩:=all_six_real_postquotient_edges_certify_the_three_original_left_rows_and_three_actual_left_inverses_at_the_prescribed_696_marks_dec27 j
  have v:=congrArg (fun u:Fin 4→K=>realLeft j *ᵥ u) (h j)
  change realLeft j *ᵥ ((earlierProjected j *ᵥ z j)+(actualLateProjected j *ᵥ w))=realLeft j *ᵥ 0 at v
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,he,hl,Matrix.zero_mulVec,zero_add,Matrix.mulVec_zero] at v
  exact congrFun v 0
 have inj:Function.Injective terminal.mulVec:=Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr actual_three_terminal_leftover_receiver_lines_have_literal_determinant_threehundredfiftysix_in_the_original_field_dec27.2))
 have hw:w=0:=inj (rows.trans (Matrix.mulVec_zero terminal).symm)
 refine ⟨hw,?_⟩
 intro j
 have hh:=h j
 simp only [hw,Matrix.mulVec_zero,add_zero] at hh
 have eq:=congrArg (fun v:Fin 4→K=>realEarlyInverse j *ᵥ v) hh
 change realEarlyInverse j *ᵥ (earlierProjected j *ᵥ z j)=realEarlyInverse j *ᵥ 0 at eq
 simpa only [Matrix.mulVec_mulVec,(all_six_real_postquotient_edges_certify_the_three_original_left_rows_and_three_actual_left_inverses_at_the_prescribed_696_marks_dec27 j).2.2,Matrix.one_mulVec,Matrix.mulVec_zero] using eq
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
