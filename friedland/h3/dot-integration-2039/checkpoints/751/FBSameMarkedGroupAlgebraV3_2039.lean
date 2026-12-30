import QRGroupedRowEliminationV3_2039
import Mathlib.LinearAlgebra.Matrix.ToLin

/- Reuse the actual QR grouped elimination, no second quotient theorem.
   The actual free source matrix may have any invertible nonbase
   action; normalizing its columns preserves available free motions. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K U G P D H:Type*} [Field K]
variable [Fintype U] [Fintype G] [Fintype P] [Fintype D] [Fintype H]
variable [DecidableEq U] [DecidableEq G] [DecidableEq D]

/-- Actual free right-coordinate change, not an extra correction. -/
theorem sm_augment_free_right (A:Matrix (U⊕G) U K) (F:Matrix U U K)
    (B:Matrix P D K) (C:H→Matrix (U⊕G) D K)
    (surF:Function.Surjective F.mulVec)
    (sur:Function.Surjective (augmentMatrix A B C).mulVec):
    Function.Surjective (augmentMatrix (A*F) B C).mulVec:=by
  classical
  apply augmentMatrix_surjective
  intro T
  obtain ⟨X,Y,l,eq⟩:=augmentMatrix_formula_of_surjective A B C sur T
  choose v hv using fun d=>surF (fun u=>X u d)
  let V:Matrix U D K:=fun u d=>v d u
  have hV:F*V=X:=by
    ext u d
    exact congrFun (hv d) u
  refine ⟨V,Y,l,?_⟩
  rw [Matrix.mul_assoc,hV,eq]

def smGroupQ (groupU:U→G):Matrix G U K:=fun g u=>if groupU u=g then 1 else 0
def smGroupOf (groupU:U→G):U⊕G→G:=Sum.elim groupU id
def smGroupCorr (seat:H→U⊕G) (v:H→D→K) (h:H):Matrix (U⊕G) D K:=
  fun l d=>if l=seat h then v h d else 0

/-- The local full target generator matrix: actual radial columns and
   actual corrections in precisely the one genuine source group. -/
def smGroupTarget (groupU:U→G) (seat:H→U⊕G)
    (B:Matrix P D K) (v:H→D→K) (g:G):Matrix D (P⊕H) K:=
  fun d q=>match q with
    | .inl p=>B p d
    | .inr h=>if smGroupOf groupU (seat h)=g then v h d else 0

omit [Fintype G] [Fintype P] [Fintype D] [Fintype H] [DecidableEq D] in
/-- A true actual row-supported correction projects to its own group. -/
theorem smGroupCorr_read (groupU:U→G) (seat:H→U⊕G)
    (v:H→D→K) (h:H) (g:G) (d:D):
    qrGroupSum2039 (smGroupQ groupU) (smGroupCorr seat v h) g d=
      if smGroupOf groupU (seat h)=g then v h d else 0:=by
  classical
  rcases hs:seat h with u|g'
  · change (if (Sum.inr g:U⊕G)=seat h then v h d else 0)+
      (∑ j:U,(if groupU j=g then (1:K) else 0)*
        (if (Sum.inl j:U⊕G)=seat h then v h d else 0))=_
    rw [hs,Finset.sum_eq_single u]
    · simp [smGroupOf]
      rfl
    · intro j _ ne
      simp [ne]
    · simp
  · change (if (Sum.inr g:U⊕G)=seat h then v h d else 0)+
      (∑ j:U,(if groupU j=g then (1:K) else 0)*
        (if (Sum.inl j:U⊕G)=seat h then v h d else 0))=_
    rw [hs]
    by_cases e:g'=g
    · subst g'
      simp [smGroupOf]
    · simp [smGroupOf,e,Ne.symm e]

omit [Fintype G] [Fintype P] [Fintype D] [DecidableEq U] [DecidableEq G] [DecidableEq D] in
/-- Exact linearity of the actual certified group row summation. -/
theorem smGroupSum_coeff (Q:Matrix G U K) (C:H→Matrix (U⊕G) D K)
    (l:H→K) (g:G) (d:D):
    qrGroupSum2039 Q (∑h,l h•C h) g d=
      ∑h,l h*qrGroupSum2039 Q (C h) g d:=by
  classical
  simp only [qrGroupSum2039,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  ac_rfl

/-- One true local target span for each group gives actual full ambient
   interpolation by the already verified QR grouped row theorem. -/
theorem smGroup_ambient_surj (groupU:U→G) (seat:H→U⊕G)
    (B:Matrix P D K) (v:H→D→K) (F:Matrix U U K)
    (surF:Function.Surjective F.mulVec)
    (each:∀g:G,Function.Surjective (smGroupTarget groupU seat B v g).mulVec):
    Function.Surjective (augmentMatrix (qrGroupFree2039 (smGroupQ groupU)*F)
      B (smGroupCorr seat v)).mulVec:=by
  classical
  apply sm_augment_free_right _ _ _ _ surF
  apply qrGroupAmbientSurj2039
  intro R
  choose z hz using fun g:G=>each g (fun d=>R g d)
  let Y:Matrix G P K:=fun g p=>z g (.inl p)
  let l:H→K:=fun h=>z (smGroupOf groupU (seat h)) (.inr h)
  refine ⟨Y,l,?_⟩
  ext g d
  have e:=congrFun (hz g) d
  change (∑ q:P⊕H,smGroupTarget groupU seat B v g d q*z g q)=R g d at e
  rw [Fintype.sum_sum_type] at e
  change (∑p:P,Y g p*B p d)+qrGroupSum2039 (smGroupQ groupU) (∑h,l h•smGroupCorr seat v h) g d=R g d
  rw [smGroupSum_coeff]
  simp only [smGroupCorr_read]
  have eqA:(∑ p:P,Y g p*B p d)=∑p:P,B p d*z g (.inl p):=by
    apply Finset.sum_congr rfl
    intro p _
    exact mul_comm _ _
  have eqB:(∑ h:H,l h*(if smGroupOf groupU (seat h)=g then v h d else 0))=
      ∑h:H,smGroupTarget groupU seat B v g d (.inr h)*z g (.inr h):=by
    apply Finset.sum_congr rfl
    intro h _
    by_cases hit:smGroupOf groupU (seat h)=g
    · simp [l,smGroupTarget,hit,mul_comm]
    · simp [smGroupTarget,hit]
  rw [eqA,eqB]
  exact e

#print axioms sm_augment_free_right
#print axioms smGroupCorr_read
#print axioms smGroupSum_coeff
#print axioms smGroup_ambient_surj
end RectangularH3.FBOriginalV24
