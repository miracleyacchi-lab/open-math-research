import FourPhysicalConfig1520
import Mathlib.Data.Matrix.ColumnRowPartitioned
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

theorem physical_full_rank1520 {b c m n D Q:ℕ}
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
    Function.Surjective (Matrix.fromCols (tangentMatrix (physicalX1520 (m:=m) (n:=n) t) y z)
      ((tangentMatrix (fun j h=>physicalX1520 (m:=m) (n:=n) t j h+physicalP1520 (m:=m) (n:=n) t u u' j h) y z-
        tangentMatrix (physicalX1520 (m:=m) (n:=n) t) y z)*physicalV1520 t w v y z)).mulVec := by

  classical
  let J:=firstGroup1442 m n
  let H:=secondGroup1442 m n
  let E:=lowPlane1442
  let E':=highPlane1442
  let x:=physicalX1520 (m:=m) (n:=n) t
  let p:=physicalP1520 (m:=m) (n:=n) t u u'
  let M:=tangentMatrix x y z
  let N:=tangentMatrix (fun j h=>x j h+p j h) y z-M
  let dep₁:=physicalDepOne1520 t w y z
  let dep₂:=physicalDepTwo1520 t v y z
  let V:=physicalV1520 t w v y z
  let A:=Matrix.fromCols M (N*V)
  change Function.Surjective A.mulVec
  apply (Contact.mulVec_injective_iff_transpose_surjective Aᵀ).mp
  intro F G hEq
  let U:=F-G
  have hU:Aᵀ.mulVec U=0 := by
    change Aᵀ.mulVecLin (F-G)=0
    rw [map_sub]
    exact sub_eq_zero.mpr hEq
  have hBase (a:ArmIndex 4 b c (m+n)):dotProduct U (fun i=>M i a)=0 := by
    have h:=congrFun hU (.inl a)
    change (∑ i,M i a*U i)=0 at h
    simpa [dotProduct,mul_comm] using h
  have hMark₁ (j:Fin D) (i:Fin m):dotProduct U (N.mulVec (dep₁ (j,i)))=0 := by
    have h:=congrFun hU (.inr (.inl (j,i)))
    change (∑ k,(N.mulVec (dep₁ (j,i))) k*U k)=0 at h
    simpa [dotProduct,mul_comm] using h
  have hMark₂ (j:Fin Q) (i:Fin n):dotProduct U (N.mulVec (dep₂ (j,i)))=0 := by
    have h:=congrFun hU (.inr (.inr (j,i)))
    change (∑ k,(N.mulVec (dep₂ (j,i))) k*U k)=0 at h
    simpa [dotProduct,mul_comm] using h
  have hHigh:=physical_side_zero1442 J H E' t (ht.comp J.injective) x p y z
    (planeAxis1442 E 0) (planeAxis1442 E 1) u (physicalX_readOne1520 t) (physicalP_readOne1520 t u u') (by intro j h;change physicalX1520 (m:=m) (n:=n) t (secondGroup1442 m n j) h=planeLine1442 highPlane1442 (t (secondGroup1442 m n j)) h;rw [physicalX_readTwo1520 t];exact (planeLine_eq1442 highPlane1442 _ _).symm) w hw U hBase hMark₁ hRank
  have hLow:=physical_side_zero1442 H J E t (ht.comp H.injective) x p y z
    (planeAxis1442 E' 0) (planeAxis1442 E' 1) u' (physicalX_readTwo1520 t) (physicalP_readTwo1520 t u u') (by intro j h;change physicalX1520 (m:=m) (n:=n) t (firstGroup1442 m n j) h=planeLine1442 lowPlane1442 (t (firstGroup1442 m n j)) h;rw [physicalX_readOne1520 t];exact (planeLine_eq1442 lowPlane1442 _ _).symm) v hv U hBase hMark₂ hRank'
  apply sub_eq_zero.mp
  funext ⟨h,v,k⟩
  exact Fin.addCases (m:=2) (n:=2) (motive:=fun h=>U (h,v,k)=0)
    (fun i=>by
      have hh:=congrFun hLow (k,(i,v))
      exact hh)
    (fun i=>by
      have hh:=congrFun hHigh (k,(i,v))
      exact hh) h
#print axioms physical_full_rank1520
end
end RectangularH3.Four.V24
