import QROriginalNumericalOrbitSelected2039
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 4000000
#check qrRawAssignX2039
#check qrRawAssignY2039
#check qrNumericalOrbit_to_poly2039
#check qrNumericalOrbit_B2_2039
#print axioms qrRawAssignX2039
#print axioms qrRawAssignY2039
#print axioms qrNumericalOrbit_to_poly2039
#print axioms qrNumericalOrbit_B2_2039
example {a b c r:Nat} {K R B:Type}
    (mark:K↪Fin r)
    (orb:QRActualOrbitRecords2039 (a:=a) (b:=b) (R:=R) (B:=B) mark) :
    QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark :=
  qrNumericalOrbit_to_poly2039 mark orb
end RectangularH3.PaperPencil
