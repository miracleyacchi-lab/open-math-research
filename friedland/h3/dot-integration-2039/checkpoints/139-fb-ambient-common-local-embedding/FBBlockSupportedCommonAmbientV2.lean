import FBCommonPolynomialSurjV3
import Mathlib.LinearAlgebra.Matrix.ToLin

/- One ambient polynomial matrix, physical row/column tags.  Instead of
   choosing a different quotient per ordered pair, perform every local
   ambient solve at one common evaluation and glue the ACTUAL columns;
   the true global radial quotient is taken only afterwards. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
universe uRow uCol
variable {K X I : Type*} {Row:Type uRow} {Col:Type uCol} [Field K] [Infinite K]
variable [Fintype I] [Fintype Row] [Fintype Col]

abbrev TaggedRows (rowTag:Row→I) (i:I) := {r:Row // rowTag r=i}

/-- A row slice of the global matrix.  Columns are NOT copied for the
    different blocks. A coefficient may only affect its actual tag. -/
def ambientSlice (rowTag:Row→I) (M:Matrix Row Col K) (i:I) :
    Matrix (TaggedRows rowTag i) Col K := M.submatrix Subtype.val id

omit [Infinite K] [Fintype I] [Fintype Row] in
/-- Surjectivity of every row slice and literal column support together
    imply surjectivity of the whole physical coefficient matrix. -/
theorem supported_ambient_from_slices (rowTag:Row→I) (colTag:Col→I)
    (M:Matrix Row Col K) (support:∀r c,rowTag r≠colTag c→M r c=0)
    (onto:∀ i,Function.Surjective (ambientSlice rowTag M i).mulVec) :
    Function.Surjective M.mulVec := by
  classical
  intro target
  choose u hu using fun i:I=>onto i (fun r=>target r.val)
  let v:Col→K:=fun c=>u (colTag c) c
  refine ⟨v,?_⟩
  funext r
  calc
    M.mulVec v r = (ambientSlice rowTag M (rowTag r)).mulVec (u (rowTag r)) ⟨r,rfl⟩ := by
      change (∑ c:Col,M r c*v c)=∑ c:Col,M r c*u (rowTag r) c
      apply Finset.sum_congr rfl
      intro c _
      by_cases h:rowTag r=colTag c
      · simp only [v,←h]
      · simp [support r c h]
    _ = target r := congrFun (hu (rowTag r)) ⟨r,rfl⟩

/-- Exact common ambient onto together with a genuine auxiliary radial
    rank condition. The single global M and Rad polynomial matrices share
    their actual evaluation; the physical column tag vanishing holds
    identically, not just at the separate witnesses. -/
theorem common_supported_ambient_with_radial {R:Type uRow} {C:Type uCol} [Fintype R] [Fintype C]
    (rowTag:Row→I) (colTag:Col→I) (M:Matrix Row Col (MvPolynomial X K))
    (Rad:Matrix R C (MvPolynomial X K))
    (supp:∀r c,rowTag r≠colTag c→M r c=0)
    (each:∀ i,∃ x:X→K,Function.Surjective ((M.submatrix (fun r:TaggedRows rowTag i=>r.val) id).map (MvPolynomial.eval x)).mulVec)
    (rad:∃ x:X→K,Function.Surjective (Rad.map (MvPolynomial.eval x)).mulVec)
    (q:MvPolynomial X K) (hq:q≠0) :
    ∃ x:X→K,MvPolynomial.eval x q≠0 ∧
      Function.Surjective (M.map (MvPolynomial.eval x)).mulVec ∧
      Function.Surjective (Rad.map (MvPolynomial.eval x)).mulVec := by
  classical
  let Rows:I⊕Unit→Type uRow:=Sum.elim (TaggedRows rowTag) (fun _=>R)
  let Cols:I⊕Unit→Type uCol:=Sum.elim (fun _=>Col) (fun _=>C)
  letI (i:I⊕Unit):Fintype (Rows i):=by
    rcases i with i|u
    · change Fintype (TaggedRows rowTag i)
      exact Fintype.ofFinite _
    · exact (inferInstance:Fintype R)
  letI (i:I⊕Unit):Fintype (Cols i):=by
    rcases i with i|u
    · exact (inferInstance:Fintype Col)
    · exact (inferInstance:Fintype C)
  letI (i:I⊕Unit):DecidableEq (Rows i):=Classical.decEq _
  let M0:(i:I⊕Unit)→Matrix (Rows i) (Cols i) (MvPolynomial X K) :=
    fun i=>match i with
    | .inl j=>M.submatrix Subtype.val id
    | .inr _=>Rad
  have hs:∀ i,∃x:X→K,Function.Surjective ((M0 i).map (MvPolynomial.eval x)).mulVec := by
    rintro (i|u)
    · exact each i
    · exact rad
  obtain ⟨x,hx,hm⟩:=common_polynomial_surjective M0 hs q hq
  refine ⟨x,hx,?_,hm (.inr ())⟩
  apply supported_ambient_from_slices rowTag colTag (M.map (MvPolynomial.eval x))
  · intro r c ne
    change MvPolynomial.eval x (M r c)=0
    rw [supp r c ne,map_zero]
  · intro i
    exact hm (.inl i)

#print axioms supported_ambient_from_slices
#print axioms common_supported_ambient_with_radial
end RectangularH3.FBOriginalV24
