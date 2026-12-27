import U2AnyActualUnrestrictedRawFieldPeriodConstrainsTheSumOfTheTrueMarkedNativePolarDimensionsWithNoGenericityAssumptionDec26R4
namespace RectangularH3.Gale.TwoSpokePhysicalMarkingDec27
open RawArbitraryFieldDimensionDec26 LinearMap
open scoped BigOperators
noncomputable section
def SpokeTable {K:Type}[Field K]{a b:ℕ}(g:Fin b→Fin a)(u:Fin a→K)(h:Fin b→K):Bank K (a+1) b:=
 fun j=>Fin.cases (-(u (g j)*h j)) (fun i=>if i=g j then h j else 0)
def firstDense {K:Type}[Field K]{a:ℕ}(u:Fin a→K):Fin (a+1)→K:=Fin.cases 1 u
/-- Nonowner bilinear marks evaluate by genuine differences, not a
new random row-equivalent matrix. All original ambient coordinates
remain accessible, including the literal first coordinate. -/
theorem dense_left_spoke {K:Type}[Field K]{a b:ℕ}(g:Fin b→Fin a)(u w:Fin a→K)(h:Fin b→K)(j:Fin b):
 leftAt (firstDense w) j (SpokeTable g u h)=(w (g j)-u (g j))*h j:=by
 classical
 rw [left_apply,Fin.sum_univ_succ]
 simp [firstDense,SpokeTable,mul_ite,sub_mul] <;> ring
theorem dense_other_original_mark {K:Type}[Field K]{a b:ℕ}(g:Fin b→Fin a)(u w:Fin a→K)(y h:Fin b→K):
 point (firstDense w) y (SpokeTable g u h)=∑j:Fin b,y j*((w (g j)-u (g j))*h j):=by
 change (∑j:Fin b,y j • leftAt (firstDense w) j) (SpokeTable g u h)=_
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,dense_left_spoke]
def groupBill {K:Type}[Field K]{a b:ℕ}(g:Fin b→Fin a)(y h:Fin b→K)(i:Fin a):K:=
 ∑j,if i=g j then y j*h j else 0
theorem proper_dense_right_spoke {K:Type}[Field K]{a b:ℕ}(g:Fin b→Fin a)
 (u:Fin a→K)(y h:Fin b→K)(i:Fin a):
 rightAt y i.succ (SpokeTable g u h)=groupBill g y h i:=by
 classical
 simp [right_apply,SpokeTable,groupBill,mul_ite]
theorem hub_dense_right_spoke {K:Type}[Field K]{a b:ℕ}(g:Fin b→Fin a)
 (u:Fin a→K)(y h:Fin b→K):
 rightAt y 0 (SpokeTable g u h)=-(∑i:Fin a,u i*groupBill g y h i):=by
 classical
 simp only [right_apply,SpokeTable,Fin.cases_zero,groupBill,Finset.mul_sum,mul_neg,Finset.sum_neg_distrib]
 congr 1
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j _
 simp [mul_ite] <;> ring
/-- Explicit coordinates for EVERY owner vanishing on the other original
unit cells and obeying its own left polars. No genericity asserted. -/
theorem real_spoke_owner_reconstructed_from_its_single_surviving_scalar_per_column
 {K:Type}[Field K]{a b:ℕ}(g:Fin b→Fin a)(u:Fin a→K)(F:Bank K (a+1) b)
 (outside:∀j i,i≠g j→F j i.succ=0)(own:∀j,leftAt (firstDense u) j F=0):
 F=SpokeTable g u (fun j=>F j (g j).succ):=by
 classical
 funext j i
 refine Fin.cases ?_ (fun i=>?_) i
 · have val := own j
   rw [left_apply,Fin.sum_univ_succ] at val
   have total:(∑t:Fin a,u t*F j t.succ)=u (g j)*F j (g j).succ:=by
     apply Finset.sum_eq_single (g j)
     · intro b' _ h
       rw [outside j b' h,mul_zero]
     · simp
   change 1*F j 0+(∑t:Fin a,u t*F j t.succ)=0 at val
   rw [one_mul,total] at val
   exact eq_neg_of_add_eq_zero_left val
 · by_cases h:i=g j
   · simp [SpokeTable,h]
   · simp [SpokeTable,h,outside j i h]
/-- A unit basis mark imposes the equality at exactly its OWN original
physical cell. This handles all forbidden cells without any enumeration. -/
theorem one_original_unit_pair_is_exactly_its_one_physical_cell
 {K:Type}[Field K]{a b:ℕ}(F:Bank K a b)(i:Fin a)(j:Fin b):
 point (Pi.single i 1) (Pi.single j 1) F=F j i:=by
 classical
 simp [point_apply,Pi.single_apply,ite_mul]
end
end RectangularH3.Gale.TwoSpokePhysicalMarkingDec27
