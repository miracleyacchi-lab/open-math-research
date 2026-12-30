import FBAugmentLift
import FBBlockSupportedCommonAmbientV3

/- One global ambient interpolation matrix.  Every free column, auxiliary
   radial column, and real ordinary/private velocity has one physical
   source/receiver block tag.  Shared rows are not allowed to move. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K A B O R F P S:Type*} [CommRing K]
variable [DecidableEq A] [DecidableEq B] [DecidableEq O]

abbrev AmbientDirection (O A B P:Type*) := (O×B)⊕((O×A)⊕((P×B)⊕(P×A)))
abbrev AmbientColumn (O A B R F P:Type*) := (F×(A×B))⊕((O×R)⊕AmbientDirection O A B P)

def ambientFree (X:O→A→K) (Y:O→B→K) (freeCell:F→A×B):Matrix O F K :=
  fun o f=>X o (freeCell f).1*Y o (freeCell f).2

def ambientRadial (Xr:R→A→K) (Yr:R→B→K):Matrix R (A×B) K :=
  fun r ab=>Xr r ab.1*Yr r ab.2

/-- Four allowed physical correction types only: ordinary B, ordinary A,
    one PRIVATE row's B-arm direction and its A-arm direction.  Owner
    coordinates refer to the fixed genuine marked product. -/
def ambientCorrection (X:O→A→K) (Y:O→B→K) (privateCell:P→A×B) (ownerA:P→A) (ownerB:P→B) :
    AmbientDirection O A B P→Matrix O (A×B) K
  | .inl ob,o,t=>if o=ob.1 then X ob.1 t.1*(if t.2=ob.2 then 1 else 0) else 0
  | .inr (.inl oa),o,t=>if o=oa.1 then (if t.1=oa.2 then 1 else 0)*Y oa.1 t.2 else 0
  | .inr (.inr (.inl pb)),o,t=>X o (privateCell pb.1).1*Y o (privateCell pb.1).2*
      (if t.1=ownerA pb.1 ∧ t.2=pb.2 then 1 else 0)
  | .inr (.inr (.inr pa)),o,t=>X o (privateCell pa.1).1*Y o (privateCell pa.1).2*
      (if t.1=pa.2 ∧ t.2=ownerB pa.1 then 1 else 0)

def ambientPhysicalMatrix (X:O→A→K) (Y:O→B→K) (Xr:R→A→K) (Yr:R→B→K)
    (freeCell:F→A×B) (privateCell:P→A×B) (ownerA:P→A) (ownerB:P→B) :
    Matrix (O×(A×B)) (AmbientColumn O A B R F P) K :=
  augmentMatrix (ambientFree X Y freeCell) (ambientRadial Xr Yr)
    (ambientCorrection X Y privateCell ownerA ownerB)

omit [DecidableEq A] [DecidableEq B] [DecidableEq O] in
def ambientRowTag (blockO:O→S) (blockB:B→S) (r:O×(A×B)) : S×S:=
  (blockO r.1,blockB r.2.2)

omit [DecidableEq A] [DecidableEq B] [DecidableEq O] in
def ambientDirectionTag (blockO:O→S) (blockB:B→S) (privateCell:P→A×B) (ownerB:P→B) :
    AmbientDirection O A B P→S×S
  | .inl ob=>(blockO ob.1,blockB ob.2)
  | .inr (.inl oa)=>(blockO oa.1,blockO oa.1)
  | .inr (.inr (.inl pb))=>(blockB (privateCell pb.1).2,blockB pb.2)
  | .inr (.inr (.inr pa))=>(blockB (privateCell pa.1).2,blockB (ownerB pa.1))

omit [DecidableEq A] [DecidableEq B] [DecidableEq O] in
def ambientColumnTag (blockO:O→S) (blockR:R→S) (blockB:B→S)
    (freeCell:F→A×B) (privateCell:P→A×B) (ownerB:P→B) :
    AmbientColumn O A B R F P→S×S
  | .inl ft=>(blockB (freeCell ft.1).2,blockB ft.2.2)
  | .inr (.inl oj)=>(blockO oj.1,blockR oj.2)
  | .inr (.inr h)=>ambientDirectionTag blockO blockB privateCell ownerB h

/-- Exact physical support of the ACTUAL global augmented matrix.  The
    base ordinary and actual radial B vectors have their single original
    block support, also when the coefficient ring is MvPolynomial. -/
theorem ambientPhysicalMatrix_supported
    (X:O→A→K) (Y:O→B→K) (Xr:R→A→K) (Yr:R→B→K)
    (freeCell:F→A×B) (privateCell:P→A×B) (ownerA:P→A) (ownerB:P→B)
    (blockO:O→S) (blockR:R→S) (blockB:B→S)
    (Ysupp:∀o b,blockB b≠blockO o→Y o b=0)
    (Yrsupp:∀r b,blockB b≠blockR r→Yr r b=0) :
    ∀r c,ambientRowTag blockO blockB r≠ambientColumnTag blockO blockR blockB freeCell privateCell ownerB c→
      ambientPhysicalMatrix X Y Xr Yr freeCell privateCell ownerA ownerB r c=0 := by
  rintro ⟨o,⟨a,b⟩⟩ (⟨f,⟨a',b'⟩⟩|(⟨i,j⟩|h)) ne
  · by_cases hd:(a,b)=(a',b')
    · have hb:b=b':=congrArg Prod.snd hd
      have hs:blockB (freeCell f).2≠blockO o:=by
        intro he
        apply ne
        exact Prod.ext he.symm (congrArg blockB hb)
      simp [ambientPhysicalMatrix,augmentMatrix,ambientFree,hd,Ysupp _ _ hs]
    · simp [ambientPhysicalMatrix,augmentMatrix,hd]
  · by_cases ho:o=i
    · subst i
      have hs:blockB b≠blockR j:=fun e=>ne (Prod.ext rfl e)
      simp [ambientPhysicalMatrix,augmentMatrix,ambientRadial,Yrsupp _ _ hs]
    · simp [ambientPhysicalMatrix,augmentMatrix,ho]
  · rcases h with ⟨i,j⟩|(⟨i,j⟩|(⟨p,j⟩|⟨p,j⟩))
    · by_cases ho:o=i
      · subst i
        have hb:b≠j:=fun e=>ne (Prod.ext rfl (congrArg blockB e))
        simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,hb]
      · simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,ho]
    · by_cases ho:o=i
      · subst i
        have hs:blockB b≠blockO o:=fun e=>ne (Prod.ext rfl e)
        simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,Ysupp _ _ hs]
      · simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,ho]
    · by_cases hb:b=j
      · subst j
        have hs:blockB (privateCell p).2≠blockO o:=by
          intro e
          exact ne (Prod.ext e.symm rfl)
        simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,Ysupp _ _ hs]
      · simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,hb]
    · by_cases hb:b=ownerB p
      · have hs:blockB (privateCell p).2≠blockO o:=by
          intro e
          exact ne (Prod.ext e.symm (congrArg blockB hb))
        simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,Ysupp _ _ hs]
      · simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,hb]

/-- Actual polynomial matrix evaluation commutes with the one literal
    augmented interpolation construction, not just its rank. -/
theorem ambientPhysicalMatrix_map {L:Type*} [CommRing L] (f:K→+*L)
    (X:O→A→K) (Y:O→B→K) (Xr:R→A→K) (Yr:R→B→K)
    (freeCell:F→A×B) (privateCell:P→A×B) (ownerA:P→A) (ownerB:P→B) :
    (ambientPhysicalMatrix X Y Xr Yr freeCell privateCell ownerA ownerB).map f=
      ambientPhysicalMatrix (fun o a=>f (X o a)) (fun o b=>f (Y o b))
        (fun r a=>f (Xr r a)) (fun r b=>f (Yr r b)) freeCell privateCell ownerA ownerB := by
  ext r c
  rcases r with ⟨o,⟨a,b⟩⟩
  rcases c with ⟨i,j⟩|(⟨i,j⟩|h)
  · by_cases e:(a,b)=j <;> simp [ambientPhysicalMatrix,augmentMatrix,ambientFree,e]
  · by_cases e:o=i <;> simp [ambientPhysicalMatrix,augmentMatrix,ambientRadial,e]
  · rcases h with ⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩))
    · by_cases ho:o=i <;> by_cases hb:b=j <;>
        simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,ho,hb]
    · by_cases ho:o=i <;> by_cases ha:a=j <;>
        simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,ho,ha]
    · by_cases ha:a=ownerA i <;> by_cases hb:b=j <;>
        simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,ha,hb]
    · by_cases ha:a=j <;> by_cases hb:b=ownerB i <;>
        simp [ambientPhysicalMatrix,augmentMatrix,ambientCorrection,ha,hb]

#print axioms ambientPhysicalMatrix_supported
#print axioms ambientPhysicalMatrix_map
end RectangularH3.FBOriginalV24
