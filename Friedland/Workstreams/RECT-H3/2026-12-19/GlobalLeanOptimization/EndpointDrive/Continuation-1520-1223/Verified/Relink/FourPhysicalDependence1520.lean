import FourPhysicalConfig1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

theorem physical_dependency_zero1520 {m n b c D Q:ℕ}
    (t:Fin (m+n)→ℂ) (y:Fin (m+n)→Fin b→ℂ) (z:Fin (m+n)→Fin c→ℂ)
    (w:Fin D→Fin m→ℂ) (v:Fin Q→Fin n→ℂ) (u u':ℕ)
    (ht:Function.Injective t)
    (hw:∀j h,∑i:Fin m,w j i*y (firstGroup1442 m n i) h=0)
    (hv:∀j h,∑i:Fin n,v j i*y (secondGroup1442 m n i) h=0) :
    tangentMatrix (physicalX1520 (m:=m) (n:=n) t) y z * physicalV1520 t w v y z=0 := by
  classical
  let x:=physicalX1520 (m:=m) (n:=n) t
  let p:=physicalP1520 (m:=m) (n:=n) t u u'
  ext i (a|a)
  · change (tangentMatrix x y z).mulVec (physicalDepOne1520 t w y z a) i=0
    have h:=physical_mark_action1442 (firstGroup1442 m n) t (ht.comp (firstGroup1442 m n).injective) x p y z
      (planeAxis1442 lowPlane1442 0) (planeAxis1442 lowPlane1442 1) (planeAxis1442 highPlane1442 0)
      u (physicalX_readOne1520 t) (physicalP_readOne1520 t u u') w hw a.1 a.2
    exact congrFun h.1 i
  · change (tangentMatrix x y z).mulVec (physicalDepTwo1520 t v y z a) i=0
    have h:=physical_mark_action1442 (secondGroup1442 m n) t (ht.comp (secondGroup1442 m n).injective) x p y z
      (planeAxis1442 highPlane1442 0) (planeAxis1442 highPlane1442 1) (planeAxis1442 lowPlane1442 0)
      u' (physicalX_readTwo1520 t) (physicalP_readTwo1520 t u u') v hv a.1 a.2
    exact congrFun h.1 i

#print axioms physical_dependency_zero1520
end
end RectangularH3.Four.V24
