import FBAugmentMatrix
import Mathlib.Tactic.LinearCombination

/- Exact row elimination in the original local ambient interpolation
   matrix. Every source group consists of its actual nonleaders and one
   leader; there are no imaginary duplicated source marks. Free rows
   have identity pivots and group leaders have a negative incidence.
   This lemma avoids computing a dense inverse of the full local map. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K U G P D H : Type*} [Field K]
variable [Fintype U]
variable [DecidableEq U]

def qrGroupFree2039 (Q : Matrix G U K) : Matrix (U⊕G) U K
  | .inl i,j => if i=j then 1 else 0
  | .inr g,j => -Q g j

def qrGroupSum2039 (Q : Matrix G U K) (T : Matrix (U⊕G) D K) : Matrix G D K :=
  fun g d => T (.inr g) d + ∑ u : U, Q g u * T (.inl u) d

/-- Real projected group correction; all correction columns are retained
    from the original source, never freely independent projected entries. -/
theorem qrGroupFreeSumZero2039 (Q : Matrix G U K) (X : Matrix U D K) :
    qrGroupSum2039 Q (qrGroupFree2039 Q * X) = 0 := by
  classical
  ext g d
  simp only [qrGroupSum2039, Matrix.mul_apply, qrGroupFree2039, neg_mul,
    Finset.sum_neg_distrib, Matrix.zero_apply]
  simp

variable [Fintype G] [Fintype D] [Fintype P] [Fintype H]
variable [DecidableEq G] [DecidableEq D]

/-- A projected solution on the real group sums lifts to a solution of
    all actual source rows by solving only the original free directions.
    The radial auxiliary rows of Y are placed at the genuine group
    leaders and all other source rows receive zero auxiliary entries. -/
theorem qrGroupAmbientSurj2039
    (Q : Matrix G U K) (B : Matrix P D K) (C : H→Matrix (U⊕G) D K)
    (projected : ∀ S:Matrix G D K, ∃Y:Matrix G P K,∃l:H→K,
      Y*B+qrGroupSum2039 Q (∑ h,l h • C h)=S) :
    Function.Surjective (augmentMatrix (qrGroupFree2039 Q) B C).mulVec := by
  classical
  apply augmentMatrix_surjective
  intro T
  obtain ⟨Y,l,hy⟩:=projected (qrGroupSum2039 Q T)
  let Y0 : Matrix (U⊕G) P K := fun i p => match i with
    | .inl _ => 0
    | .inr g => Y g p
  let W : Matrix (U⊕G) D K := ∑ h,l h • C h
  let X : Matrix U D K := fun u d => T (.inl u) d-W (.inl u) d
  refine ⟨X,Y0,l,?_⟩
  change qrGroupFree2039 Q * X+Y0*B+W=T
  ext i d
  rcases i with u|g
  · change ((∑v:U,(if u=v then (1:K) else 0)*X v d)+(∑p:P,(0:K)*B p d))+W (.inl u) d=T (.inl u) d
    have hfree:(∑v:U,(if u=v then (1:K) else 0)*X v d)=X u d:=by
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ ne; simp [Ne.symm ne]
      · simp
    rw [hfree]
    simp [X]
  · have h:=congrFun (congrFun hy g) d
    change (∑p:P,Y g p*B p d)+(W (.inr g) d+∑u:U,Q g u*W (.inl u) d)=
      T (.inr g) d+∑u:U,Q g u*T (.inl u) d at h
    change ((∑u:U,(-Q g u)*(T (.inl u) d-W (.inl u) d))+(∑p:P,Y g p*B p d))+W (.inr g) d=T (.inr g) d
    simp_rw [neg_mul,mul_sub]
    rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib]
    linear_combination h

#print axioms qrGroupFreeSumZero2039
#print axioms qrGroupAmbientSurj2039
end RectangularH3.FBOriginalV24
