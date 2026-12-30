import QRLocalWitnessFromProjectedV3_2039
namespace RectangularH3.FAOriginalQR2039
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option autoImplicit false

structure QRLocalIntegerFactors2039 (p:QRPairSpec2039) where
  X : QRLOsrc2039 p→QRLA2039 p→ℤ
  Y : QRLOsrc2039 p→QRLBsrc2039 p→ℤ
  RX : QRLOdst2039 p→QRLA2039 p→ℤ
  RY : QRLOdst2039 p→QRLBdst2039 p→ℤ
  sameX : ∀ (l:QRLOsrc2039 p) (l':QRLOdst2039 p), l.val=l'.val→qrlsame p=true→X l=RX l'
  sameY : ∀ (l:QRLOsrc2039 p) (l':QRLOdst2039 p) (b:QRLBsrc2039 p) (b':QRLBdst2039 p), l.val=l'.val→b.val=b'.val→qrlsame p=true→Y l b=RY l' b'

def QRLocalIntegerFactors2039.complex {p:QRPairSpec2039} (D:QRLocalIntegerFactors2039 p):QRLocalFactors2039 p where
  X:=fun i j=>(D.X i j:ℂ)
  Y:=fun i j=>(D.Y i j:ℂ)
  RX:=fun i j=>(D.RX i j:ℂ)
  RY:=fun i j=>(D.RY i j:ℂ)
  sameX:=by intro l l' h hs;funext j; exact congrArg (fun f:QRLA2039 p→ℤ=>(f j:ℂ)) (D.sameX l l' h hs)
  sameY:=by intro l l' b b' h h' hs; exact congrArg (fun x:ℤ=>(x:ℂ)) (D.sameY l l' b b' h h' hs)

def qrIntegerA {p:QRPairSpec2039} (D:QRLocalIntegerFactors2039 p):Matrix (QRLOsrc2039 p) (QRLU2039 p) ℤ :=
  fun i j=>D.X i (qrlocalFreeA p j)*D.Y i (qrlocalFreeB p j)
def qrIntegerB {p:QRPairSpec2039} (D:QRLocalIntegerFactors2039 p):Matrix (QRLP2039 p) (QRLD2039 p) ℤ :=
  fun i j=>if h:i.val<qrlNr p then D.RX ⟨i.val,h⟩ (qrlocalRecvA p j)*D.RY ⟨i.val,h⟩ (qrlocalRecvB p j)
      else if j.val=qrlCp p*(qrlt p).width then 1 else 0

def qrIntegerV {p:QRPairSpec2039} (D:QRLocalIntegerFactors2039 p) : QRLCorr2039 p→QRLOsrc2039 p→ℤ
  | .inl ob,i=>if i=ob.1 then 1 else 0
  | .inr (.inl oa),i=>if i=oa.val.1 then 1 else 0
  | .inr (.inr (.inl pb)),i=>D.X i (qrlocalPrivateA p pb.1)*D.Y i (qrlocalPrivateB p pb.1)
  | .inr (.inr (.inr pa)),i=>D.X i (qrlocalPrivateA p pa.val.1)*D.Y i (qrlocalPrivateB p pa.val.1)

def qrIntegerW {p:QRPairSpec2039} (D:QRLocalIntegerFactors2039 p) : QRLCorr2039 p→QRLD2039 p→ℤ
  | .inl ob,j=>D.X ob.1 (qrlocalRecvA p j)*(if qrlocalRecvB p j=ob.2 then 1 else 0)
  | .inr (.inl oa),j=>(if qrlocalRecvA p j=oa.val.2 then 1 else 0)*
      D.Y oa.val.1 ⟨(qrlocalRecvB p j).val,by
        have e:=(qrl_shape_gates p).2.2.2.2.2.2.2 oa.property
        have ht:=(qrlocalRecvB p j).isLt
        exact lt_of_lt_of_le ht (le_of_eq (congrArg QRBlockShape2039.width e).symm)⟩
  | .inr (.inr (.inl pb)),j=>if qrlocalRecvA p j=qrlocalPrivateOwner p pb.1 ∧ qrlocalRecvB p j=pb.2 then 1 else 0
  | .inr (.inr (.inr pa)),j=>if qrlocalRecvA p j=pa.val.2 ∧ (qrlocalRecvB p j).val=0 then 1 else 0

theorem qrIntegerA_read {p:QRPairSpec2039} (D:QRLocalIntegerFactors2039 p) (i:QRLOsrc2039 p) (j:QRLU2039 p):
    ((qrIntegerA D).map (Int.castRingHom ℂ)) i j=qrlocalA p D.complex i j := by
  exact Int.cast_mul _ _

theorem qrIntegerB_read {p:QRPairSpec2039} (D:QRLocalIntegerFactors2039 p) (i:QRLP2039 p) (j:QRLD2039 p):
    ((qrIntegerB D).map (Int.castRingHom ℂ)) i j=qrlocalB p D.complex i j := by
  by_cases h:i.val<qrlNr p
  · simp [qrIntegerB,qrlocalB,QRLocalIntegerFactors2039.complex,h] <;> rfl
  · by_cases z:j.val=qrlCp p*(qrlt p).width <;> simp [qrIntegerB,qrlocalB,h,z]

theorem qrIntegerCorr_read {p:QRPairSpec2039} (D:QRLocalIntegerFactors2039 p) (q:QRLCorr2039 p) (i:QRLOsrc2039 p) (j:QRLD2039 p):
    ((outer (qrIntegerV D q) (qrIntegerW D q)).map (Int.castRingHom ℂ)) i j=qrlocalCorr p D.complex q i j := by
  rcases q with ob|oa|pb|pa
  · by_cases e:i=ob.1 <;> by_cases z:qrlocalRecvB p j=ob.2 <;>
      simp [outer,qrIntegerV,qrIntegerW,qrlocalCorr,QRLocalIntegerFactors2039.complex,e,z]
  · by_cases e:i=oa.val.1 <;> by_cases z:qrlocalRecvA p j=oa.val.2 <;>
      simp [outer,qrIntegerV,qrIntegerW,qrlocalCorr,QRLocalIntegerFactors2039.complex,e,z]
  · by_cases z:qrlocalRecvA p j=qrlocalPrivateOwner p pb.1 ∧ qrlocalRecvB p j=pb.2 <;>
      simp [outer,qrIntegerV,qrIntegerW,qrlocalCorr,QRLocalIntegerFactors2039.complex,z]
  · by_cases z:qrlocalRecvA p j=pa.val.2 ∧ (qrlocalRecvB p j).val=0 <;>
      simp [outer,qrIntegerV,qrIntegerW,qrlocalCorr,QRLocalIntegerFactors2039.complex,z]

variable {H W G:Type*} [Fintype H] [Fintype G] [DecidableEq H] [DecidableEq W] [DecidableEq G]

theorem qr_integer_localWitness2039 {p:QRPairSpec2039} (D:QRLocalIntegerFactors2039 p) (pick:H→QRLCorr2039 p)
    (cert:QRProjectedCertificate2039 (W:=W) (G:=G) (qrIntegerA D) (qrIntegerB D)
      (fun h=>qrIntegerV D (pick h)) (fun h=>qrIntegerW D (pick h))):QRLocalWitness2039 p :=
  qrLocalWitnessFromProjected2039 p D.complex (qrIntegerA D) (qrIntegerB D) pick
    (fun h=>qrIntegerV D (pick h)) (fun h=>qrIntegerW D (pick h))
    (qrIntegerA_read D) (qrIntegerB_read D) (fun h=>qrIntegerCorr_read D (pick h)) cert
#print axioms qrIntegerA_read
#print axioms qrIntegerB_read
#print axioms qrIntegerCorr_read
#print axioms qr_integer_localWitness2039
end
end RectangularH3.FAOriginalQR2039
