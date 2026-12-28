import TheGenuineV24ThreeDimensionalHeadHasOneTruePlaneConfigurationPreservingItsExistingOpenWhileAvoidingEveryOriginalCollinearTripleAndEveryConcurrenceOfThreeDisjointPairLinesDec27
import AnyRealEvenChainThreeArmsGiveTheExactCommonExternalCrossRowsAndPredecessorFreeInternalArmsDec28
namespace RectangularH3.GenericEvenPairedChainDec28
open RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
open scoped BigOperators Classical
noncomputable section
variable {h r B C:ℕ}{E:Type}[Field E][CharZero E]
variable (D:Roster h r)(marks:Roster.PairKey B C r→E)
abbrev TrueThreeHead (B C:ℕ)(E:Type):=Fin 3→Matrix (Fin C) (Fin B) E

/-- Owner 0 stores every ACTUAL odd-head mark, but its physical form has
three slices instead of two. All later physical owners and their indexed
pair coordinates are identical to the previous full-r Roster. No head
mark is removed from any later owner's outside singleton roster. -/
def oddEvaluate (headDir:D.Within 0→P3 E)(head:TrueThreeHead B C E)
 (tail:TForm h B C E)(s:D.Slots)(y:Fin B→E)(z:Fin C→E):E:=
 if own:s.1=0 then dot3 (headDir (own ▸ s.2)) (fun d=>readYZ (head d) y z)
 else (readYZ (tail s.1 0) y z+(s.2.1.val:E)*readYZ (tail s.1 1) y z)+
    (s.2.2.val:E)*(if predecessor s.1=0 then readYZ (head 0) y z else readYZ (tail (predecessor s.1) 0) y z)

def TrueOddThreeArmsVanish (headDir:D.Within 0→P3 E)(head:TrueThreeHead B C E)(tail:TForm h B C E):Prop:=
 (∀s:D.Slots,∀d,readYZ (head d) (fixedY D marks s) (fixedZ D marks s)=0)∧
 (∀s:D.Slots,∀i d,readYZ (tail i d) (fixedY D marks s) (fixedZ D marks s)=0)∧
 (∀s:D.Slots,∀y,oddEvaluate D headDir head tail s y (fixedZ D marks s)=0)∧
 (∀s:D.Slots,∀z,oddEvaluate D headDir head tail s (fixedY D marks s) z=0)

end

noncomputable section

/-- Actual owned head arms: the head used its own three coordinates, not
an artificial two-coordinate slope or cyclic predecessor. -/
theorem odd_head_real_owned_arms_are_its_same_three_physical_arms_dec28
 {h r B C:ℕ}{E:Type}[Field E][CharZero E]
 (D:Roster h r)(marks:Roster.PairKey B C r→E)
 (dir:D.Within 0→P3 E)(head:TrueThreeHead B C E)(tail:TForm h B C E)
 (zero:TrueOddThreeArmsVanish D marks dir head tail):
 (∀p:D.Within 0,∀d,readYZ (head d) (fixedY D marks ⟨0,p⟩) (fixedZ D marks ⟨0,p⟩)=0)∧
 (∀p:D.Within 0,∀z,dot3 (dir p) (fun d=>readYZ (head d) (fixedY D marks ⟨0,p⟩) z)=0)∧
 (∀p:D.Within 0,∀y,dot3 (dir p) (fun d=>readYZ (head d) y (fixedZ D marks ⟨0,p⟩))=0) := by
 refine ⟨?_,?_,?_⟩
 · intro p d;exact zero.1 ⟨0,p⟩ d
 · intro p z
   simpa [oddEvaluate] using zero.2.2.2 ⟨0,p⟩ z
 · intro p y
   simpa [oddEvaluate] using zero.2.2.1 ⟨0,p⟩ y

variable {h r B C:ℕ}{E:Type}[Field E][CharZero E]
variable (D:Roster h r)(marks:Roster.PairKey B C r→E)

/-- Exactly the original next-owner tilted pair difference on the same
physical marks, with the TRUE distinguished head slice. All other
outside groups are singleton by the existing roster, including their
whole marked coordinates. No cyclic edge into the 3D head is required. -/
theorem odd_head_real_next_group_arms_imply_the_same_actual_external_cross_rows_dec28
 (dir:D.Within 0→P3 E)(head:TrueThreeHead B C E)(tail:TForm h B C E)
 (zero:TrueOddThreeArmsVanish D marks dir head tail)
 (g:D.OutsideKey 0)(i j:Fin (D.outsideSize 0 g))(ne:i≠j):
 readYZ (head 0) (outsideY D marks 0 g j) (outsideZ D marks 0 g i)=0 := by
 rcases g with q|s
 · let X:D.Slots:=⟨successor 0,q,i⟩
   let Y:D.Slots:=⟨successor 0,q,j⟩
   let v:=readYZ (head 0) (fixedY D marks Y) (fixedZ D marks X)
   let w:=readYZ (tail (successor 0) 0) (fixedY D marks Y) (fixedZ D marks X)+
      (q.val:E)*readYZ (tail (successor 0) 1) (fixedY D marks Y) (fixedZ D marks X)
   have hx:w+(i.val:E)*v=0:=by
     simpa only[oddEvaluate,X,dif_neg (distinctSuccessor (0:Owner h)),predecessorOfSuccessor,if_pos rfl,if_true,v,w] using zero.2.2.1 X (fixedY D marks Y)
   have hy:w+(j.val:E)*v=0:=by
     simpa only[oddEvaluate,Y,dif_neg (distinctSuccessor (0:Owner h)),predecessorOfSuccessor,if_pos rfl,if_true,v,w] using zero.2.2.2 Y (fixedZ D marks X)
   have nz:(i.val:E)≠(j.val:E):=by
     exact_mod_cast (show i.val≠j.val from fun e=>ne (Fin.ext e))
   have eq:((i.val:E)-(j.val:E))*v=0:=by
     rw[sub_mul]
     linear_combination hx-hy
   exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr nz)
 · have hi:i.val<1:=by
     have z:=i.isLt
     change i.val<1 at z
     exact z
   have hj:j.val<1:=by
     have z:=j.isLt
     change j.val<1 at z
     exact z
   exact (ne (Fin.ext (by omega))).elim

/-- Once the ACTUAL three-dimensional head vanished, its zero first
slice is precisely the old predecessor scalar needed by owner 1, and
all existing physical tail arms can be read from the full original r
marks. The dummy two slices of owner zero are both zero. They are never
used to claim a two-dimensional proof for the head. -/
theorem after_the_actual_three_dimensional_head_is_zero_the_same_full_roster_supplies_existing_actual_tail_three_arms_dec28
 (dir:D.Within 0→P3 E)(head:TrueThreeHead B C E)(tail:TForm h B C E)
 (zero:TrueOddThreeArmsVanish D marks dir head tail)(headZero:head=0)(stub:tail 0=0):
 ThreeActualArmsVanish D marks tail := by
 have read(s:D.Slots)(y:Fin B→E)(z:Fin C→E)(ne:s.1≠0):oddEvaluate D dir head tail s y z=evaluate D tail s y z := by
   unfold oddEvaluate evaluate
   rw[dif_neg ne]
   by_cases eq:predecessor s.1=0
   · rw[if_pos eq,eq,headZero,stub];rfl
   · rw[if_neg eq]
 have first(s:D.Slots)(y:Fin B→E)(z:Fin C→E)(eq:s.1=0):evaluate D tail s y z=0:=by
   rcases s with ⟨i,q,j⟩
   change i=0 at eq
   subst i
   have e:(j.val:E)=0:=by exact_mod_cast (D.firstNativeTiltZero (⟨q,j⟩:D.Within 0))
   simp only[evaluate,stub,e,zero_mul,add_zero]
   simp[readYZ]
 refine ⟨zero.2.1,?_,?_⟩
 · intro s y
   by_cases eq:s.1=0
   · exact first s y (fixedZ D marks s) eq
   · rw[←read s y (fixedZ D marks s) eq];exact zero.2.2.1 s y
 · intro s z
   by_cases eq:s.1=0
   · exact first s (fixedY D marks s) z eq
   · rw[←read s (fixedY D marks s) z eq];exact zero.2.2.2 s z

/-- The complete original tail induction is reused verbatim at the same
r and all original pair labels, after the real 3D head vanishes. The
existing two-dimensional per-owner lemma is used only at genuine tail
indices, never at the odd head. -/
theorem same_original_full_mark_roster_with_its_real_odd_head_zero_and_native_tail_steps_has_all_slices_zero_dec28
 (dir:D.Within 0→P3 E)(head:TrueThreeHead B C E)(tail:TForm h B C E)
 (zero:TrueOddThreeArmsVanish D marks dir head tail)(headZero:head=0)(stub:tail 0=0)
 (tailStep:∀T:TForm h B C E,ThreeActualArmsVanish D marks T→∀i:Owner h,i≠0→T (predecessor i)=0→T i=0):
 head=0∧tail=0 := by
 refine ⟨headZero,?_⟩
 have ev:=after_the_actual_three_dimensional_head_is_zero_the_same_full_roster_supplies_existing_actual_tail_three_arms_dec28 D marks dir head tail zero headZero stub
 apply eliminateAllByRealForwardInduction tail
 intro i pri
 by_cases eq:i=0
 · rw[eq];exact stub
 · exact tailStep tail ev i eq (pri.resolve_left eq)
end
end RectangularH3.GenericEvenPairedChainDec28
