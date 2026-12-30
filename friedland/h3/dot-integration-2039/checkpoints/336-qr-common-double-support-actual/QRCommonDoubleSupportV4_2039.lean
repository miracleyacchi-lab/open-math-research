import FBBlockSupportedCommonAmbientV3

/- One polynomial family for actual ambient and actual radial slices.
   The local samples may differ. Both whole onto assertions hold at the
   SAME evaluation because finite common polynomial surjectivity is used
   for the block-supported matrices, not arbitrary self-contained ranks. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
universe uA uB
variable {K X I J:Type*} [Field K] [Infinite K]
variable [Fintype I] [Fintype J]
variable {A:Type uA} {B:Type uB} {C:Type uA} {D:Type uB}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem common_double_supported_ambient2039
    (rt:A→I) (ct:B→I) (st:C→J) (dt:D→J)
    (M:Matrix A B (MvPolynomial X K))
    (Rad:Matrix C D (MvPolynomial X K))
    (suppM:∀ a b,rt a≠ct b→M a b=0)
    (suppR:∀ c d,st c≠dt d→Rad c d=0)
    (eachM:∀ i,∃ x:X→K,Function.Surjective
      ((M.submatrix (fun r:TaggedRows rt i=>r.val) id).map (eval x)).mulVec)
    (eachR:∀ i,∃ x:X→K,Function.Surjective
      ((Rad.submatrix (fun r:TaggedRows st i=>r.val) id).map (eval x)).mulVec)
    (q:MvPolynomial X K) (hq:q≠0) :
    ∃ x:X→K,eval x q≠0 ∧ Function.Surjective (M.map (eval x)).mulVec ∧
      Function.Surjective (Rad.map (eval x)).mulVec := by
  classical
  let R (i:J):Type uA := TaggedRows st i
  let (i:J):Fintype (R i):=Fintype.ofFinite _
  let (i:J):DecidableEq (R i):=Classical.decEq _
  let P (i:J):Matrix (R i) D (MvPolynomial X K):=Rad.submatrix Subtype.val id
  obtain ⟨x,_,hs⟩:=common_polynomial_surjective P eachR (1:MvPolynomial X K) one_ne_zero
  have radOnto:Function.Surjective (Rad.map (eval x)).mulVec := by
    apply supported_ambient_from_slices st dt (Rad.map (eval x))
    · intro c d ne
      change eval x (Rad c d)=0
      rw [suppR c d ne,map_zero]
    · exact hs
  exact common_supported_ambient_with_radial rt ct M Rad suppM eachM ⟨x,radOnto⟩ q hq

#print axioms common_double_supported_ambient2039
end RectangularH3.FBOriginalV24
