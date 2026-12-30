import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/- The genuine common actual radial map is surjective. Complete its
   transpose to an actual full frame by a basis of the kernel of one true
   left inverse. The resulting quotient kills the same radial columns
   and is the identity on the fixed complement. No arbitrary test normals. -/
namespace RectangularH3.FBOriginalV24
open Matrix LinearMap Module
open scoped BigOperators
variable {K U R E:Type*} [Field K] [Fintype U] [Fintype R] [Fintype E]
variable [DecidableEq U] [DecidableEq R] [DecidableEq E]

/-- Equality of actual matrix actions on all vectors implies literal
    matrix equality, by a single standard coordinate column at a time. -/
theorem matrix_eq_of_mulVec_read {I J:Type*} [Fintype J] [DecidableEq J]
    (A B:Matrix I J K) (h:∀v,A.mulVec v=B.mulVec v):A=B := by
  ext i j
  have t:=congrFun (h (Pi.single j (1:K))) i
  simpa [Matrix.mulVec_single,Matrix.col] using t

/-- Actual complementary frame and actual quotient from FULL true radial
    rank. The chosen complement vectors are fixed ambient basis vectors in
    a genuine subspace; they are not independent physical marks. -/
theorem actual_base_completion (Rad:Matrix R U K) (sur:Function.Surjective Rad.mulVec)
    (axis:U≃R⊕E) :
    ∃ L:Matrix R U K,∃ C:Matrix U E K,∃F:Matrix E U K,
      L*Rad.transpose=1 ∧ L*C=0 ∧ F*Rad.transpose=0 ∧ F*C=1 := by
  classical
  obtain ⟨Rt,rt⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp sur
  let L:Matrix R U K:=Rt.transpose
  have hl:L*Rad.transpose=1:=by
    rw [←Matrix.transpose_mul,rt,Matrix.transpose_one]
  have retract (v:R→K):L.mulVec (Rad.transpose.mulVec v)=v:=by
    rw [Matrix.mulVec_mulVec,hl,Matrix.one_mulVec]
  let l:=L.mulVecLin
  let r:=Rad.transpose.mulVecLin
  let W:=LinearMap.ker l
  have ls:Function.Surjective l:=fun z=>⟨r z,retract z⟩
  have d:=l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ls,finrank_top,Module.finrank_pi,Module.finrank_pi] at d
  have ca:=Fintype.card_congr axis
  rw [Fintype.card_sum] at ca
  have dim:finrank K W=Fintype.card E:=by
    change finrank K (LinearMap.ker l)=_
    omega
  let byE:Fin (finrank K W)≃E:=Fintype.equivOfCardEq ((Fintype.card_fin _).trans dim)
  let b: (E→K)≃ₗ[K] W:=((Module.finBasis K W).reindex byE).equivFun.symm
  let cf:=W.subtype.comp b.toLinearMap
  let p0: (U→K)→ₗ[K] (U→K):=LinearMap.id-r.comp l
  have p_mem (v:U→K):p0 v∈W:=by
    change l (v-r (l v))=0
    rw [map_sub]
    change L.mulVec v-L.mulVec (Rad.transpose.mulVec (L.mulVec v))=0
    rw [retract,sub_self]
  let pr:=p0.codRestrict W p_mem
  let ff:=b.symm.toLinearMap.comp pr
  let C:Matrix U E K:=LinearMap.toMatrix' cf
  let F:Matrix E U K:=LinearMap.toMatrix' ff
  have readC (v:E→K):C.mulVec v=(b v).val:=LinearMap.toMatrix'_mulVec cf v
  have readF (v:U→K):F.mulVec v=b.symm (pr v):=LinearMap.toMatrix'_mulVec ff v
  have killC (v:E→K):L.mulVec (C.mulVec v)=0:=by
    rw [readC]
    exact (b v).property
  have killR (v:R→K):pr (r v)=0:=by
    apply Subtype.ext
    change r v-r (l (r v))=0
    change Rad.transpose.mulVec v-Rad.transpose.mulVec (L.mulVec (Rad.transpose.mulVec v))=0
    rw [retract,sub_self]
  have compC (v:E→K):pr (C.mulVec v)=b v:=by
    apply Subtype.ext
    change C.mulVec v-r (l (C.mulVec v))=(b v).val
    change C.mulVec v-Rad.transpose.mulVec (L.mulVec (C.mulVec v))=(b v).val
    rw [killC,Matrix.mulVec_zero,sub_zero,readC]
  refine ⟨L,C,F,hl,?_,?_,?_⟩
  · apply matrix_eq_of_mulVec_read
    intro v
    rw [←Matrix.mulVec_mulVec,killC,Matrix.zero_mulVec]
  · apply matrix_eq_of_mulVec_read
    intro v
    rw [←Matrix.mulVec_mulVec,readF,Matrix.zero_mulVec]
    change b.symm (pr (r v))=0
    rw [killR,map_zero]
  · apply matrix_eq_of_mulVec_read
    intro v
    rw [←Matrix.mulVec_mulVec,readF,compC,LinearEquiv.symm_apply_apply,Matrix.one_mulVec]

#print axioms matrix_eq_of_mulVec_read
#print axioms actual_base_completion
end RectangularH3.FBOriginalV24
