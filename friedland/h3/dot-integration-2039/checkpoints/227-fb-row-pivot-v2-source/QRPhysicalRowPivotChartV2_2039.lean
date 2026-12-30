import QRSharedAdjugateV3_2039
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- SOURCE only. Exact physical coordinate partition for a shared row
   (or the full domain B1 array flattened). Uses accepted adjugate chart.
   All variables are actual free coordinate columns; no denominators as
   independent chart variables. -/
namespace FAHall2039
open Matrix
open scoped BigOperators
set_option Elab.async false

variable {K I J E H : Type*} [Fintype I] [Fintype J] [Fintype E]
    [DecidableEq I] [CommRing K]

def splitPivot2039 (e:I⊕J≃E) (C:Matrix I E K):Matrix I I K :=
  C.submatrix id (e ∘ Sum.inl)
def splitFree2039 (e:I⊕J≃E) (C:Matrix I E K):Matrix I J K :=
  C.submatrix id (e ∘ Sum.inr)

noncomputable def splitRowChart2039 (e:I⊕J≃E)
    (C:Matrix I E K) (Y:Matrix J H K):Matrix E H K :=
  fun i h=>match e.symm i with
    | .inl u=> (-( (splitPivot2039 e C).adjugate * (splitFree2039 e C*Y))) u h
    | .inr v=> ((splitPivot2039 e C).det • Y) v h

omit [DecidableEq I] in
theorem splitRowChart_mul2039 (e:I⊕J≃E)
    (C:Matrix I E K) (X:Matrix E H K) :
    C*X = splitPivot2039 e C*(X.submatrix (e ∘ Sum.inl) id)+
      splitFree2039 e C*(X.submatrix (e ∘ Sum.inr) id) := by
  classical
  ext i h
  rw [Matrix.mul_apply]
  have eq:=Fintype.sum_equiv e (fun u:I⊕J=>C i (e u)*X (e u) h)
    (fun v:E=>C i v*X v h) (fun u=>rfl)
  rw [←eq]
  simp [Fintype.sum_sum_type,splitPivot2039,splitFree2039,Matrix.mul_apply]

variable {K' : Type*} [CommRing K']
omit [Fintype E] in
theorem splitRowChart_map2039 (f:K→+*K') (e:I⊕J≃E)
    (C:Matrix I E K) (Y:Matrix J H K) :
    (splitRowChart2039 e C Y).map f =
      splitRowChart2039 e (C.map f) (Y.map f) := by
  have p:(splitPivot2039 e C).map f=splitPivot2039 e (C.map f):=rfl
  have q:(splitFree2039 e C).map f=splitFree2039 e (C.map f):=rfl
  have hfree:=sharedRowChart_evalFree2039 f (splitPivot2039 e C) Y
  have hpivot:=sharedRowChart_evalPivot2039 f (splitPivot2039 e C) (splitFree2039 e C) Y
  rw [p] at hfree
  rw [p,q] at hpivot
  ext i h
  rcases hi:e.symm i with u|v
  · simpa only [splitRowChart2039,Matrix.map_apply,hi] using congrFun (congrFun hpivot u) h
  · simpa only [splitRowChart2039,Matrix.map_apply,hi] using congrFun (congrFun hfree v) h

theorem splitRowChart_cover2039 {L:Type*} [Field L]
    (e:I⊕J≃E) (C:Matrix I E L) (X:Matrix E H L)
    (hd:(splitPivot2039 e C).det≠0) (hx:C*X=0):
    ∃Y:Matrix J H L, X=splitRowChart2039 e C Y := by
  let A:=X.submatrix (e ∘ Sum.inl) id
  let B:=X.submatrix (e ∘ Sum.inr) id
  have eq:splitPivot2039 e C*A+splitFree2039 e C*B=0 := by
    exact (splitRowChart_mul2039 e C X).symm.trans hx
  obtain ⟨Y,hy,hA⟩:=sharedRowChart_cover2039 (splitPivot2039 e C)
    (splitFree2039 e C) A B hd eq
  refine ⟨Y,?_⟩
  ext i h
  rcases hi:e.symm i with u|v
  · have ei:e (.inl u)=i:=by rw [←hi,e.apply_symm_apply]
    have h:=congrFun (congrFun hA u) h
    simpa only [A,Matrix.submatrix_apply,Function.comp_apply,ei,id_eq,
      splitRowChart2039,hi] using h
  · have ei:e (.inr v)=i:=by rw [←hi,e.apply_symm_apply]
    have h:=congrFun (congrFun hy v) h
    simpa only [B,Matrix.submatrix_apply,Function.comp_apply,ei,id_eq,
      splitRowChart2039,hi] using h

#print axioms splitRowChart_mul2039
#print axioms splitRowChart_map2039
#print axioms splitRowChart_cover2039
end FAHall2039
