import QRFixedKey00CertificateV4_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey00
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxHeartbeats 6000000

theorem readA (i:QRLOsrc2039 p) (j:QRLU2039 p) :
    (A.map (Int.castRingHom ℂ)) i j=qrlocalA p factors i j := by
  change ((X i (qrlocalFreeA p j)*Y i (qrlocalFreeB p j):ℤ):ℂ)=
    factors.X i (qrlocalFreeA p j)*factors.Y i (qrlocalFreeB p j)
  exact Int.cast_mul _ _

theorem readB (i:QRLP2039 p) (j:QRLD2039 p) :
    (B.map (Int.castRingHom ℂ)) i j=qrlocalB p factors i j := by
  have h:i.val<qrlNr p := by change i.val<11; exact i.isLt
  change ((B i j:ℤ):ℂ)=qrlocalB p factors i j
  simp [B,qrlocalB,factors,h]
  rfl

theorem readC (h:Fin 6) (i:QRLOsrc2039 p) (j:QRLD2039 p) :
    ((outer (v h) (w h)).map (Int.castRingHom ℂ)) i j=qrlocalCorr p factors (pick h) i j := by
  have z:qrlocalRecvB p j=(⟨0,by decide +kernel⟩:QRLBdst2039 p):=Fin.ext (by
    have hj:(qrlocalRecvB p j).val<1:=(qrlocalRecvB p j).isLt
    change (qrlocalRecvB p j).val=0
    omega)
  by_cases e:i=row h
  · simp [outer,v,w,pick,qrlocalCorr,factors,e,z]
  · simp [outer,v,w,pick,qrlocalCorr,e]

theorem localWitness : QRLocalWitness2039 p :=
  qrLocalWitnessFromProjected2039 p factors A B pick v w readA readB readC cert
#print axioms localWitness
end
end RectangularH3.FAOriginalQR2039.FixedKey00
