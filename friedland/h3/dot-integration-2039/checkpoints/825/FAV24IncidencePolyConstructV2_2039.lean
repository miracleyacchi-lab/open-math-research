import FAV24IncidenceRingMaps2V2_2039
open RectangularH3 Matrix MvPolynomial
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r:Nat} (P:IncPlan a b r)

def incPolyY : Fin r→Fin b→MvPolynomial (IncVar b c r) ℂ :=
 fun t k=>X (.inl (t,k))
def incPolyZ : Fin r→Fin c→MvPolynomial (IncVar b c r) ℂ :=
 fun t k=>X (.inr (t,k))

def incPolyT : Matrix (TensorIndex a b c) ((ArmIndex a b c r⊕IncF P)⊕IncK P)
    (MvPolynomial (IncVar b c r) ℂ) :=
 incIdealR P (incPolyY (b:=b) (c:=c) (r:=r)) (incPolyZ (b:=b) (c:=c) (r:=r))
def incPolyDet (i:Fin a) (j:Fin (P.M i)) : MvPolynomial (IncVar b c r) ℂ :=
 (incLocalAR P (incPolyY (b:=b) (c:=c) (r:=r)) i j).det

private theorem incPolyY_read (u:IncVar b c r→ℂ) :
 (fun t k=>eval u (incPolyY (b:=b) (c:=c) (r:=r) t k))=incYEval u := by
 funext t k
 simp [incPolyY,incYEval]
private theorem incPolyZ_read (u:IncVar b c r→ℂ) :
 (fun t k=>eval u (incPolyZ (b:=b) (c:=c) (r:=r) t k))=incZEval u := by
 funext t k
 simp [incPolyZ,incZEval]

theorem incPolyReadT (u:IncVar b c r→ℂ) :
 (incPolyT P).map (eval u)=incIdeal P (incYEval u) (incZEval u) := by
 unfold incPolyT
 rw [incIdealR_map,incPolyY_read,incPolyZ_read,incIdealR_complex]

theorem incPolyReadDet (u:IncVar b c r→ℂ) (i:Fin a) (j:Fin (P.M i)) :
 eval u (incPolyDet (c:=c) P i j)=(incLocalA P (incYEval u) i j).det := by
 unfold incPolyDet
 rw [(eval u).map_det]
 change ((incLocalAR P (incPolyY (b:=b) (c:=c) (r:=r)) i j).map (eval u)).det=_
 rw [incLocalAR_map,incPolyY_read,incLocalAR_complex]

theorem grid_of_incidence_local
 (detWitness:∀i j,∃Y:Fin r→Fin b→ℂ,(incLocalA P Y i j).det≠0)
 (localFill:∀g,∃Y:Fin r→Fin b→ℂ,∃Z:Fin r→Fin c→ℂ,
   Function.Surjective (receiverBlock2039 (incIdeal P Y Z) (incIdealTag P) g).mulVec) :
 GridSpan a b c r :=
 grid_of_incidence_polyTransport P (incPolyT P) (incPolyDet (c:=c) P)
   (incPolyReadT P) (incPolyReadDet P) detWitness localFill

#print axioms incPolyReadT
#print axioms incPolyReadDet
#print axioms grid_of_incidence_local
end
end RectangularH3.FA2039S
