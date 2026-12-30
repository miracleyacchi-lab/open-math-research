import QROriginalWeakSeedCoreV8_2039

namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := instFintypeMarkPairArm_sharp699 a b r
#check qrWeakRows_ann2039
#check qrOriginalOrbitToWeak2039
#print axioms qrWeakRows_ann2039
#print axioms qrOriginalOrbitToWeak2039

example {a b c r n:ℕ} {K R B J:Type}
    [Fintype K] [Fintype R] [Fintype B] [Fintype J]
    (mark:K↪Fin r) (peer:K→J↪K) (ho:∀i j,peer i j≠i)
    (e:Fin n≃(B⊕R)⊕J)
    (seed:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark) :
    QRWeakSeed2039 (a:=a) (b:=b) (c:=c) (n:=n) (fun i=>mark i) :=
  qrOriginalOrbitToWeak2039 mark peer ho e seed

end RectangularH3.PaperPencil
