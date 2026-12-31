import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Exact pair5 two deficient colors and third color. Ordinary X_mark rows
   are characteristic vectors of literal equality partition classes, so
   their sum is the actual all-ones vector. The explicit private-chain
   and two marked-col0 corrections solve all remaining quotient entries.
   No finite-field or rank sampling here: R is an arbitrary field matrix. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
variable {K:Type*} [CommRing K]

/-- Representative of each literal equality class in the five groups:
    {0,1,2}; {2,3}; {3,4}; {4,5}; {0,1}. -/
def pair5Rep (g:Fin 5) (i:Fin 6):Fin 6 :=
  if g=0 ∧ (i=1∨i=2) then 0 else
  if g=1 ∧ i=3 then 2 else
  if g=2 ∧ i=4 then 3 else
  if g=3 ∧ i=5 then 4 else
  if g=4 ∧ i=1 then 0 else i

def pair5Delta (R:Fin 5→Fin 6→K) (i:Fin 5):K:=
  if i=0 then R 0 0-R 0 1 else
  if i=1 then R 0 1-R 0 2 else
  if i=2 then R 1 2-R 1 3 else
  if i=3 then R 2 3-R 2 4 else R 3 4-R 3 5

/-- One actual private coefficient per marked owner in this source color. -/
def pair5Private (R:Fin 5→Fin 6→K) (i:Fin 6):K:=
  if i=0 then pair5Delta R 0+pair5Delta R 1+pair5Delta R 2+pair5Delta R 3+pair5Delta R 4 else
  if i=1 then pair5Delta R 1+pair5Delta R 2+pair5Delta R 3+pair5Delta R 4 else
  if i=2 then pair5Delta R 2+pair5Delta R 3+pair5Delta R 4 else
  if i=3 then pair5Delta R 3+pair5Delta R 4 else
  if i=4 then pair5Delta R 4 else 0

/-- The one real extra correction owner0 at group5 of this color. -/
def pair5Extra (R:Fin 5→Fin 6→K):K:=
  R 4 0-R 4 1-(pair5Private R 0-pair5Private R 1)

def pair5Residual (R:Fin 5→Fin 6→K) (g:Fin 5) (i:Fin 6):K:=
  R g i-pair5Private R i-(if g=4∧i=0 then pair5Extra R else 0)

/-- After the true private corrections, the remaining target is constant
    on every literal equality class. This is an identity for arbitrary R. -/
theorem pair5_residual_class (R:Fin 5→Fin 6→K) (g:Fin 5) (i:Fin 6) :
    pair5Residual R g i=pair5Residual R g (pair5Rep g i) := by
  fin_cases g <;> fin_cases i <;>
    simp [pair5Residual,pair5Rep,pair5Extra,pair5Private,pair5Delta] <;> ring

theorem pair5_rep_idem (g:Fin 5) (i:Fin 6):pair5Rep g (pair5Rep g i)=pair5Rep g i := by
  fin_cases g <;> fin_cases i <;> decide +kernel

/-- Ordinary source labels are exactly actual equality classes. The
    indicator vectors are ordinary X_mark products at y=e_c+αe0,
    not fictitious tangent coordinates. -/
abbrev Pair5Class (g:Fin 5):= {i:Fin 6 // pair5Rep g i=i}

theorem pair5_ordinary_class_solve (R:Fin 5→Fin 6→K) (g:Fin 5) (i:Fin 6) :
    (∑ j:Pair5Class g,pair5Residual R g j.val*(if pair5Rep g i=j.val then 1 else 0))=pair5Residual R g i := by
  classical
  let e:Pair5Class g:=⟨pair5Rep g i,pair5_rep_idem g i⟩
  rw [Finset.sum_eq_single e]
  · have he:pair5Rep g i=e.val:=rfl
    rw [if_pos he,mul_one]
    exact (pair5_residual_class R g i).symm
  · intro j _ hj
    have ne:pair5Rep g i≠j.val:=fun h=>hj (Subtype.ext h.symm)
    simp [ne]
  · simp

/-- The third color: first group has {1,2}, other three are full. -/
def pair5ThirdRep (g:Fin 4) (i:Fin 6):Fin 6:=if g=0∧i=2 then 1 else i

def pair5ThirdPrivate (R:Fin 4→Fin 6→K) (i:Fin 6):K:=if i=1 then R 0 1-R 0 2 else 0

def pair5ThirdResidual (R:Fin 4→Fin 6→K) (g:Fin 4) (i:Fin 6):K:=R g i-pair5ThirdPrivate R i

theorem pair5_third_residual_class (R:Fin 4→Fin 6→K) (g:Fin 4) (i:Fin 6) :
    pair5ThirdResidual R g i=pair5ThirdResidual R g (pair5ThirdRep g i) := by
  fin_cases g <;> fin_cases i <;>
    simp [pair5ThirdResidual,pair5ThirdRep,pair5ThirdPrivate]

theorem pair5_third_rep_idem (g:Fin 4) (i:Fin 6):pair5ThirdRep g (pair5ThirdRep g i)=pair5ThirdRep g i := by
  fin_cases g <;> fin_cases i <;> decide +kernel

abbrev Pair5ThirdClass (g:Fin 4):={i:Fin 6 // pair5ThirdRep g i=i}

theorem pair5_third_ordinary_class_solve (R:Fin 4→Fin 6→K) (g:Fin 4) (i:Fin 6) :
    (∑ j:Pair5ThirdClass g,pair5ThirdResidual R g j.val*(if pair5ThirdRep g i=j.val then 1 else 0))=pair5ThirdResidual R g i := by
  classical
  let e:Pair5ThirdClass g:=⟨pair5ThirdRep g i,pair5_third_rep_idem g i⟩
  rw [Finset.sum_eq_single e]
  · have he:pair5ThirdRep g i=e.val:=rfl
    rw [if_pos he,mul_one]
    exact (pair5_third_residual_class R g i).symm
  · intro j _ hj
    have ne:pair5ThirdRep g i≠j.val:=fun h=>hj (Subtype.ext h.symm)
    simp [ne]
  · simp

#print axioms pair5_residual_class
#print axioms pair5_rep_idem
#print axioms pair5_ordinary_class_solve
#print axioms pair5_third_residual_class
#print axioms pair5_third_rep_idem
#print axioms pair5_third_ordinary_class_solve
end RectangularH3.FBOriginalV24
