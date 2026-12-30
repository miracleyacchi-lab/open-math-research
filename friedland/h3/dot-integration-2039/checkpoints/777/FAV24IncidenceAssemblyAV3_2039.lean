import FAV24IncidenceColumnReadsV5_2039
namespace RectangularH3.FA2039S
open RectangularH3 Matrix
open scoped BigOperators
noncomputable section
variable {a b c r : Nat} (P : IncPlan a b r)
abbrev IncK (P:IncPlan a b r) := Σ i:Fin a,Σ _j:Fin (P.M i),Fin (P.d i)
abbrev IncF (P:IncPlan a b r) := Σ i:Fin a,Σ _j:Fin (P.M i),IncRows P i
def incKernelMatrix (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) :
    Matrix (ArmIndex a b c r⊕IncQ P) (IncK P) ℂ :=
 fun col p=>incTailK P Y Z p.1 p.2.1 p.2.2 col
theorem incKernelMatrix_cancel (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) :
 incBase P Y Z*incKernelMatrix P Y Z=0 := by
 classical
 ext t p
 rcases p with ⟨i,j,h⟩
 exact congrFun (incAdjCancel (incBase P Y Z) (incLocalC P Z i j)
   (incLocalF P Z i j) (incLocalA P Y i j)
   (incTailVector P (c:=c) i j h) (incTailLocal P Y i j h)
   (incLocalRead P Y Z i j) (incTailRead P Y Z i j h)) t

def incFullCols (Z:Fin r→Fin c→ℂ) : Matrix (TensorIndex a b c) (IncF P) ℂ :=
 fun t p=>incLocalF P Z p.1 p.2.1 t p.2.2
def incSpecialCols (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) :=
 incPerturb P Y Z*incKernelMatrix P Y Z
def incIdeal (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) :=
 ((tangentMatrix (incBaseX P) Y Z).fromCols (incFullCols P Z)).fromCols (incSpecialCols P Y Z)

theorem incPureLift (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (q:IncRows P i)
 (hn:(incLocalA P Y i j).det≠0) :
 ∃v:(ArmIndex a b c r⊕IncQ P)→ℂ,(incBase P Y Z).mulVec v=fun t=>incLocalF P Z i j t q := by
 let v:=fun p=>(incLocalC P Z i j*(incLocalA P Y i j).adjugate) p q
 have e:(incBase P Y Z).mulVec v=(incLocalA P Y i j).det • (fun t=>incLocalF P Z i j t q) := by
   funext t
   exact congrFun (congrFun (incAdjPure (incBase P Y Z) (incLocalC P Z i j)
     (incLocalF P Z i j) (incLocalA P Y i j) (incLocalRead P Y Z i j)) t) q
 refine ⟨((incLocalA P Y i j).det)⁻¹ • v,?_⟩
 rw [Matrix.mulVec_smul,e,inv_smul_smul₀ hn]

private theorem incSurjOfColumnLifts {I J K:Type*} [Fintype J] [Fintype K]
 (A:Matrix I J ℂ) (B:Matrix I K ℂ)
 (lift:∀k,∃v:J→ℂ,A.mulVec v=fun i=>B i k)
 (h:Function.Surjective B.mulVec) : Function.Surjective A.mulVec := by
 classical
 choose v hv using lift
 let L:Matrix J K ℂ:=fun j k=>v k j
 have he:A*L=B:=by ext i k;exact congrFun (hv k) i
 intro y
 obtain ⟨w,hw⟩:=h y
 exact ⟨L.mulVec w,by rw [Matrix.mulVec_mulVec,he,hw]⟩

private theorem incMulVecUnit {I J:Type*} [Fintype J] [DecidableEq J]
 (A:Matrix I J ℂ) (q:J) :
 A.mulVec (fun p=>if p=q then 1 else 0)=fun i=>A i q := by
 funext i
 change (∑p:J,A i p*(if p=q then 1 else 0))=A i q
 rw [Finset.sum_eq_single q]
 · simp
 · intro p _ hp; simp [hp]
 · simp

theorem incAugSurj (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (hn:∀i j,(incLocalA P Y i j).det≠0)
 (fill:Function.Surjective (incIdeal P Y Z).mulVec) :
 Function.Surjective ((incBase P Y Z).fromCols (incSpecialCols P Y Z)).mulVec := by
 classical
 refine incSurjOfColumnLifts _ (incIdeal P Y Z) ?_ fill
 intro col
 rcases col with (ar|⟨i,j,q⟩)|sp
 · refine ⟨fun p=>@ite ℂ (p=Sum.inl (Sum.inl ar)) (Classical.propDecidable _) 1 0,?_⟩
   exact incMulVecUnit ((incBase P Y Z).fromCols (incSpecialCols P Y Z)) (Sum.inl (Sum.inl ar))
 · obtain ⟨v,hv⟩:=incPureLift P Y Z i j q (hn i j)
   refine ⟨Sum.elim v (fun _=>0),?_⟩
   rw [Matrix.fromCols_mulVec]
   change (incBase P Y Z).mulVec v + (incSpecialCols P Y Z).mulVec 0 = _
   rw [Matrix.mulVec_zero,add_zero]
   exact hv
 · refine ⟨fun p=>@ite ℂ (p=Sum.inr sp) (Classical.propDecidable _) 1 0,?_⟩
   exact incMulVecUnit ((incBase P Y Z).fromCols (incSpecialCols P Y Z)) (Sum.inr sp)
#print axioms incKernelMatrix_cancel
#print axioms incPureLift
#print axioms incAugSurj
end
end RectangularH3.FA2039S
