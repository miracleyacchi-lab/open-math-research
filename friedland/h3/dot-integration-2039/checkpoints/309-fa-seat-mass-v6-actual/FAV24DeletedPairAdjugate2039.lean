import FAV24Cofactor2039

open Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {R I J : Type*} [CommRing R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- A literal selected square baseline minor, with its true original
column embedding. The cofactors below require no inverse or chosen
quotient coordinates and remain polynomial even at singular values. -/
def deletedMinor2039 (M : Matrix I J R) (e : I↪J) : Matrix I I R :=
  M.submatrix id e

def deletedMinorColumn2039 (M : Matrix I J R) (e : I↪J) (q : J) : I→R :=
  (deletedMinor2039 M e).adjugate.mulVec (fun i=>M i q)

/-- The actual old baseline coefficient vector of one designated
deleted column. Only the retained minor labels can enter its correction.
No independently selected projected column appears. -/
def deletedPairKernel2039 (M : Matrix I J R) (e : I↪J) (q : J) : J→R :=
  fun j=>(if j=q then (deletedMinor2039 M e).det else 0)-
    ∑i:I,if e i=j then deletedMinorColumn2039 M e q i else 0

theorem deletedMinorMass2039 (M : Matrix I J R) (e : I↪J) (q : J) (i : I) :
    ∑x:I,M i (e x)*deletedMinorColumn2039 M e q x =
      (deletedMinor2039 M e).det*M i q := by
  change ((deletedMinor2039 M e).mulVec
    ((deletedMinor2039 M e).adjugate.mulVec (fun i=>M i q))) i=_
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate]
  simp [Matrix.mulVec,dotProduct,Matrix.one_apply,mul_comm]

/-- M times the above literal baseline coefficient vector is zero
for every actual M, including singular selected minors. -/
theorem deletedPairKernel_cancel2039 (M : Matrix I J R) (e : I↪J) (q : J) :
    M.mulVec (deletedPairKernel2039 M e q)=0 := by
  funext i
  unfold Matrix.mulVec dotProduct deletedPairKernel2039
  simp only [Pi.zero_apply,mul_sub,Finset.sum_sub_distrib]
  have a : (∑j:J,M i j*(if j=q then (deletedMinor2039 M e).det else 0))=
      (deletedMinor2039 M e).det*M i q := by
    rw [Finset.sum_eq_single q]
    · simp [mul_comm]
    · intro j _ ne
      simp [ne]
    · simp
  have b : (∑j:J,M i j*(∑x:I,if e x=j then deletedMinorColumn2039 M e q x else 0))=
      ∑x:I,M i (e x)*deletedMinorColumn2039 M e q x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (e x)]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  rw [a,b,deletedMinorMass2039,sub_self]

/-- Every original column outside the retained minor has the exact
private pivot claimed for the designated deleted pair. -/
theorem deletedPairKernel_private2039 (M : Matrix I J R) (e : I↪J) (q j : J)
    (outside : j∉Set.range e) :
    deletedPairKernel2039 M e q j=
      if j=q then (deletedMinor2039 M e).det else 0 := by
  unfold deletedPairKernel2039
  have h : (∑i:I,if e i=j then deletedMinorColumn2039 M e q i else 0)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun e' =>outside ⟨i,e'⟩)
  rw [h,sub_zero]

#print axioms deletedMinorMass2039
#print axioms deletedPairKernel_cancel2039
#print axioms deletedPairKernel_private2039
end
end RectangularH3.FA2039S
