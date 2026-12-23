import FourPhysicalDependence1520
import FourPhysicalRank1520
import FourAffineGrid1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

theorem physical_both_sides_grid1442 {b c m n D Q:ℕ}
    (t:Fin (m+n)→ℂ) (y:Fin (m+n)→Fin b→ℂ) (z:Fin (m+n)→Fin c→ℂ)
    (w:Fin D→Fin m→ℂ) (v:Fin Q→Fin n→ℂ)
    (u u':ℕ)
    (ht:Function.Injective t)
    (hw:∀j h,∑i:Fin m,w j i*y (firstGroup1442 m n i) h=0)
    (hv:∀j h,∑i:Fin n,v j i*y (secondGroup1442 m n i) h=0)
    (hRank:Function.Surjective (sideMatrix1442 (t∘secondGroup1442 m n)
      (y∘secondGroup1442 m n) (z∘secondGroup1442 m n) (t∘firstGroup1442 m n)
      (fun h i=>y (firstGroup1442 m n i) h) (z∘firstGroup1442 m n) w u).mulVec)
    (hRank':Function.Surjective (sideMatrix1442 (t∘firstGroup1442 m n)
      (y∘firstGroup1442 m n) (z∘firstGroup1442 m n) (t∘secondGroup1442 m n)
      (fun h i=>y (secondGroup1442 m n i) h) (z∘secondGroup1442 m n) v u').mulVec) :
    GridSpan 4 b c (m+n) := by

  classical
  exact tangent_affine_grid1520 (physicalX1520 (m:=m) (n:=n) t) (physicalP1520 (m:=m) (n:=n) t u u') y z
    (physicalV1520 t w v y z)
    (physical_dependency_zero1520 t y z w v u u' ht hw hv)
    (physical_full_rank1520 t y z w v u u' ht hw hv hRank hRank')

#print axioms physical_both_sides_grid1442
end
end RectangularH3.Four.V24
