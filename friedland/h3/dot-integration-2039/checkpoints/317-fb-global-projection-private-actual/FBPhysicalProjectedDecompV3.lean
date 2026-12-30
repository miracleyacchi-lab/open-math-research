import FBPhysicalCellPartitionV2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel

/- Exact Cartesian partition sum, separated from the full physical
   projected slope theorem to avoid deep definitional simplification.
   The three branches are the existing genuine physical cells. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K Mark R B A D O E:Type*} [CommRing K] [DecidableEq Mark]
variable [Fintype Mark] [Fintype R] [Fintype B] [Fintype A] [Fintype D]

theorem physical_cell_mul_decomp (ax:Mark⊕R≃A) (bx:Mark⊕B≃D)
    (G:Matrix E (A×D) K) (T:Matrix O (A×D) K)
    (Rec:Matrix E (PhysicalRecord Mark R B) K) (Free:Matrix E (R×B) K)
    (gFixed:∀e i,G e (physicalFixedCell ax bx i)=0)
    (gRec:∀e j,G e (physicalRecordCell ax bx j)=Rec e j)
    (gFree:∀e j,G e (physicalFreeCell ax bx j)=Free e j) :
    G*T.transpose =
      Rec*(T.submatrix id (physicalRecordCell ax bx)).transpose+
      Free*(T.submatrix id (physicalFreeCell ax bx)).transpose := by
  classical
  ext e o
  change (∑ u:A×D,G e u*T o u)=
    (∑ j:PhysicalRecord Mark R B,Rec e j*T o (physicalRecordCell ax bx j))+
      ∑ j:R×B,Free e j*T o (physicalFreeCell ax bx j)
  rw [←Equiv.sum_comp (physicalCellEquiv ax bx) (fun u=>G e u*T o u)]
  rw [Fintype.sum_sum_type]
  have hFixed:(∑ i:Mark,G e (physicalCellEquiv ax bx (.inl i))*
      T o (physicalCellEquiv ax bx (.inl i)))=0:=by
    apply Finset.sum_eq_zero
    intro i _
    change G e (physicalFixedCell ax bx i)*T o (physicalFixedCell ax bx i)=0
    rw [gFixed,zero_mul]
  rw [hFixed,zero_add,Fintype.sum_sum_type]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro j _
    change G e (physicalRecordCell ax bx j)*T o (physicalRecordCell ax bx j)=_
    rw [gRec]
  · apply Finset.sum_congr rfl
    intro j _
    change G e (physicalFreeCell ax bx j)*T o (physicalFreeCell ax bx j)=_
    rw [gFree]

/-- Pure additive rearrangement for the actual projected slope closure.
    The large real matrix expressions are only arguments, never expanded
    by a generic ring normalizer. -/
theorem physical_slope_balance {V:Type*} [AddCommGroup V] (s f o w:V)
    (h:f+o-w= -s):s-w+f+o=0:=by
  calc
    s-w+f+o=(f+o-w)+s:=by abel
    _=0:=by rw [h,neg_add_cancel]

#print axioms physical_cell_mul_decomp
#print axioms physical_slope_balance
end RectangularH3.FBOriginalV24
