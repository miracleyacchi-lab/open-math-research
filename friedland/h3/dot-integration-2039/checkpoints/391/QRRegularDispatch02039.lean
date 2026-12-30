import QRRegularLayoutData2039

/- Literal regular QR layout 13x16x49;r135, exact original
   class shape keys only. No rank theorem except conditional local offer. -/
namespace RectangularH3.FAOriginalQR2039.QRRegularDispatch02039

def shapes : QRRegularShapes2039 := ⟨3,14,1,2,1,3⟩
theorem countOK : QRRegularCountsOK2039 shapes 13 16 135 5 0 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

def layout : QRLayout2039 13 16 135 5 (0+1) :=
  qrRegularLayout2039 shapes countOK

def bank : List QRRawPairKey2039 := [⟨13,5,⟨3,14,1⟩,⟨3,14,1⟩,true⟩,⟨13,5,⟨1,3,0⟩,⟨1,3,0⟩,true⟩,⟨13,5,⟨3,14,1⟩,⟨3,14,1⟩,false⟩,⟨13,5,⟨3,14,1⟩,⟨1,3,0⟩,false⟩,⟨13,5,⟨1,3,0⟩,⟨3,14,1⟩,false⟩]

theorem sameCover : ∀g:Fin 3,0<qrTableCount2039 5 0 1 g→
    (⟨13,5,qrRegularClassShape2039 shapes g,qrRegularClassShape2039 shapes g,true⟩:QRRawPairKey2039)∈bank := by
  decide +kernel

theorem distinctCover : ∀g j:Fin 3,0<qrTableCount2039 5 0 1 g→0<qrTableCount2039 5 0 1 j→
    (g≠j∨2≤qrTableCount2039 5 0 1 g)→
    (⟨13,5,qrRegularClassShape2039 shapes g,qrRegularClassShape2039 shapes j,false⟩:QRRawPairKey2039)∈bank := by
  decide +kernel

theorem allCover : ∀i j,qrLayoutPairKey2039 layout i j∈bank :=
  qrRegularLayoutCoverage2039 shapes countOK bank sameCover distinctCover

#print axioms countOK
#print axioms sameCover
#print axioms distinctCover
#print axioms allCover
end RectangularH3.FAOriginalQR2039.QRRegularDispatch02039
