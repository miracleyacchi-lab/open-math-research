import FAV24IncidenceAdjugate2039
open Matrix
namespace RectangularH3.FA2039S
noncomputable section
variable {I J H:Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype H]

omit [Fintype J] [Fintype H] in
/-- Columns of the adjugate bank are precisely the existing incKernel
construction on the corresponding real tail column. -/
theorem incAdjBankCols (A:Matrix I I ℂ) (C:Matrix J I ℂ)
 (D:Matrix J H ℂ) (V:Matrix I H ℂ) :
 (fun j h=>incKernel A C (fun k=>D k h) (fun k=>V k h) j : Matrix J H ℂ) =
    A.det • D-C*A.adjugate*V := by
 ext j h
 have e:(C*A.adjugate*V) j h=C.mulVec (A.adjugate.mulVec (fun i=>V i h)) j := by
   change ((C*A.adjugate).mulVec (fun i=>V i h)) j=_
   rw [Matrix.mulVec_mulVec]
 change A.det*D j h-C.mulVec (A.adjugate.mulVec (fun i=>V i h)) j=
   A.det*D j h-(C*A.adjugate*V) j h
 rw [e]

omit [Fintype J] in
/-- Exact local relation gives an actual adjugate-kernel-bank combination.
No selected inverse entries, no rank oracle. -/
theorem incAdjBankSpan (A:Matrix I I ℂ) (C:Matrix J I ℂ)
 (D:Matrix J H ℂ) (V:Matrix I H ℂ) (a:I→ℂ) (b:H→ℂ)
 (hn:A.det≠0) (cancel:A.mulVec a+V.mulVec b=0) :
 ((A.det • D)-C*A.adjugate*V).mulVec (A.det⁻¹ • b)=C.mulVec a+D.mulVec b := by
 have hAdj:A.adjugate.mulVec (A.mulVec a)=A.det • a := by
   rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 have hsum:A.det • a+A.adjugate.mulVec (V.mulVec b)=0 := by
   have h:=congrArg A.adjugate.mulVec cancel
   rw [Matrix.mulVec_add,hAdj,Matrix.mulVec_zero] at h
   exact h
 have hsumC:A.det • C.mulVec a+C.mulVec (A.adjugate.mulVec (V.mulVec b))=0 := by
   have h:=congrArg C.mulVec hsum
   rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_zero] at h
   exact h
 have hC:C.mulVec (A.adjugate.mulVec (V.mulVec b))=-(A.det • C.mulVec a) := by
   calc
     _ = (A.det • C.mulVec a+C.mulVec (A.adjugate.mulVec (V.mulVec b)))-A.det • C.mulVec a := by
       rw [add_comm,add_sub_cancel_right]
     _ = _ := by rw [hsumC,zero_sub]
 have hprod:(C*A.adjugate*V).mulVec b=C.mulVec (A.adjugate.mulVec (V.mulVec b)) := by
   rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
 have hbank:((A.det • D)-C*A.adjugate*V).mulVec b =
      A.det • (C.mulVec a+D.mulVec b) := by
   rw [Matrix.sub_mulVec,Matrix.smul_mulVec,hprod,hC,sub_neg_eq_add,smul_add]
   exact add_comm _ _
 rw [Matrix.mulVec_smul,hbank,inv_smul_smul₀ hn]

#print axioms incAdjBankCols
#print axioms incAdjBankSpan
end
end RectangularH3.FA2039S
