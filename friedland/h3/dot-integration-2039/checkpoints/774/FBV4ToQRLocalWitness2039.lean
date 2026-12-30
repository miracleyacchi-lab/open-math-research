import FBV4LocalOriginalTemplateV5_2039
import QRLocalOriginalTemplate2039
namespace RectangularH3.FBOriginalV24
open FAOriginalQR2039
noncomputable section
def v4QRShape (s:V4Block):QRBlockShape2039:=⟨s.width,s.height,s.marked⟩
def v4QRSpec (p:Fin 19):QRPairSpec2039 :=
  ⟨v4la p,6,v4QRShape (v4ls p),v4QRShape (v4lt p),v4lsame p,by decide,by
    have h:=v4l_shape_gates p
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,?_⟩
    intro e
    exact congrArg v4QRShape (h.2.2.2.2.2.2.2 e)⟩
def v4ToQRFactors (p:Fin 19) (D:V4LocalFactors p):QRLocalFactors2039 (v4QRSpec p):=
  ⟨D.X,D.Y,D.RX,D.RY,D.sameX,D.sameY⟩
theorem v4ToQRLocalWitness (p:Fin 19) (h:V4LocalWitness p):QRLocalWitness2039 (v4QRSpec p):=by
  obtain ⟨D,hD⟩:=h
  refine ⟨v4ToQRFactors p D,?_⟩
  exact hD
#print axioms v4ToQRLocalWitness
end
end RectangularH3.FBOriginalV24
