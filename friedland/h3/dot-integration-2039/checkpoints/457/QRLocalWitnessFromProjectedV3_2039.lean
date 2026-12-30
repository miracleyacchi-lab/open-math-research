import QRLocalOriginalTemplate2039
import QRProjectedCertificateSoundV3_2039
import FBV4SubfamilyIntoFullLocal
namespace RectangularH3.FAOriginalQR2039
open Matrix RectangularH3.FBOriginalV24
noncomputable section
variable {H W G : Type*} [Fintype H] [Fintype W] [Fintype G] [DecidableEq H] [DecidableEq W] [DecidableEq G]
omit [Fintype W] in
theorem qrLocalWitnessFromProjected2039 (p:QRPairSpec2039) (D:QRLocalFactors2039 p)
    (A:Matrix (QRLOsrc2039 p) (QRLU2039 p) ℤ) (B:Matrix (QRLP2039 p) (QRLD2039 p) ℤ)
    (pick:H→QRLCorr2039 p) (v:H→QRLOsrc2039 p→ℤ) (w:H→QRLD2039 p→ℤ)
    (readA:∀ i j,(A.map (Int.castRingHom ℂ)) i j=qrlocalA p D i j)
    (readB:∀ i j,(B.map (Int.castRingHom ℂ)) i j=qrlocalB p D i j)
    (readC:∀ h i j,((outer (v h) (w h)).map (Int.castRingHom ℂ)) i j=qrlocalCorr p D (pick h) i j)
    (cert:QRProjectedCertificate2039 (W:=W) (G:=G) A B v w) : QRLocalWitness2039 p := by
  classical
  refine ⟨D,?_⟩
  exact v4_actual_subfamily_into_full
    (Equiv.refl (QRLOsrc2039 p)) (Equiv.refl (QRLD2039 p)) id id pick
    (qrlocalA p D) (qrlocalB p D) (qrlocalCorr p D)
    (A.map (Int.castRingHom ℂ)) (B.map (Int.castRingHom ℂ))
    (fun h => (outer (v h) (w h)).map (Int.castRingHom ℂ))
    readA readB readC (qrProjectedCertificateSound2039 A B v w cert)
#print axioms qrLocalWitnessFromProjected2039
end
end RectangularH3.FAOriginalQR2039
