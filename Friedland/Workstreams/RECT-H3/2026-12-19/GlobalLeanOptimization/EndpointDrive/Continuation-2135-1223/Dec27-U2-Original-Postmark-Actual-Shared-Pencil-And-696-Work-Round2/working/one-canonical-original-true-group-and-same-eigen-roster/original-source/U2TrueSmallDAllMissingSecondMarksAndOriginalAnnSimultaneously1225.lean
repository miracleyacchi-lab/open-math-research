import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import NodalGeneric
namespace RectangularH3.Gale
open Matrix LinearMap
open scoped BigOperators
noncomputable section
/-- V24 6.108 in the OTHER branch f<b: the missing b-f auxiliary
second factors are actual vectors annihilating the very same b-by-f
coefficient frame M. Matching all these factors is equivalent to the
true source R belonging to range(M); the coefficient read is fixed
and linear for all owners, not selected again per owner. -/
theorem u2_exactly_b_minus_f_real_second_marks_for_same_F1355
    {K I B:Type}[Field K][Fintype I][Fintype B][DecidableEq I][DecidableEq B]
    (M:Matrix B I K)(p:I↪B)(hp:IsUnit (M.submatrix p _root_.id).det):
    ∃(read:(B→K)→ₗ[K](I→K))(y:((Set.range p)ᶜ:Set B)→B→K),
      (∀x:I→K,read (M*ᵥx)=x) ∧
      (∀R:B→K,(∀j,∑t,y j t*R t=0) ↔ R=M*ᵥ(read R)) ∧
      ((fun _:B=>(1:K))∈LinearMap.range M.mulVecLin→∀j,∑t,y j t=0):=by
  classical
  let A:=M.submatrix p _root_.id
  let take:(B→K)→ₗ[K](I→K):=LinearMap.pi (fun i=>LinearMap.proj (p i))
  let read: (B→K)→ₗ[K](I→K):=A⁻¹.mulVecLin.comp take
  let C:=M*A⁻¹
  let y(j:((Set.range p)ᶜ:Set B))(t:B):K:=(if t=j.val then 1 else 0)-∑i,if t=p i then C j.val i else 0
  have lft(x:I→K):read (M*ᵥx)=x:=by
    change A⁻¹*ᵥ(A*ᵥx)=x
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hp,Matrix.one_mulVec]
  have pvt(R:B→K)(i:I):(M*ᵥread R) (p i)=R (p i):=by
    change (A*ᵥ(A⁻¹*ᵥ(take R))) i=R (p i)
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hp,Matrix.one_mulVec];rfl
  have expr(j:((Set.range p)ᶜ:Set B))(R:B→K):(∑t,y j t*R t)=R j.val-(M*ᵥread R) j.val:=by
    have a:(∑t, (∑i,if t=p i then C j.val i else 0)*R t)=∑i,C j.val i*R (p i):=by
      simp_rw [Finset.sum_mul];rw [Finset.sum_comm];simp [ite_mul]
    have b:(C*ᵥtake R)=M*ᵥread R:=by
      change (M*A⁻¹)*ᵥ(take R)=_
      rw [←Matrix.mulVec_mulVec]
      rfl
    change (∑t,((if t=j.val then 1 else 0)-(∑i,if t=p i then C j.val i else 0))*R t)=_
    simp only [sub_mul,Finset.sum_sub_distrib,a]
    rw [←b]
    simp [Matrix.mulVec,dotProduct,take,ite_mul]
  have both(R:B→K): (∀j,∑t,y j t*R t=0) ↔ R=M*ᵥread R:=by
    constructor
    · intro all;funext t
      by_cases pp:t∈Set.range p
      · obtain ⟨i,rfl⟩:=pp;exact (pvt R i).symm
      · exact sub_eq_zero.mp ((expr ⟨t,pp⟩ R).symm.trans (all ⟨t,pp⟩))
    · intro same j;exact (expr j R).trans (sub_eq_zero.mpr (congrFun same j.val))
  refine ⟨read,y,lft,both,?_⟩
  rintro ⟨x,hx⟩
  change M*ᵥx=(fun _:B=>(1:K)) at hx
  have matchAll: (fun _:B=>(1:K))=M*ᵥread (fun _:B=>(1:K)):=by rw [←hx,lft]
  intro j;simpa using (both _).mpr matchAll j
#print axioms u2_exactly_b_minus_f_real_second_marks_for_same_F1355
end
end RectangularH3.Gale
namespace RectangularH3.Gale
open Matrix LinearMap
open scoped BigOperators
noncomputable section
/-- Honest addition of the b-f section 6.108 marks. The two arms at the
old owner are unaltered. The new radial equations are equivalent to
original R in this same F; no fictitious degree or padding of r. -/
theorem u2_small_d_all_extra_original_marks_iff_same_source1356
    {I A B P:Type}[Fintype I][Fintype A][Fintype B][DecidableEq I][DecidableEq B][DecidableEq A]
    (M:Matrix B I ℂ)(p:I↪B)(hp:IsUnit (M.submatrix p _root_.id).det)
    (a0:A)(x:P→A→ℂ)(y:P→B→ℂ):
    ∃(c:(B→ℂ)→ₗ[ℂ](I→ℂ))(ys:((Set.range p)ᶜ:Set B)→B→ℂ),
    (∀v:I→ℂ,c (M*ᵥv)=v) ∧
    Fintype.card ((Set.range p)ᶜ:Set B)=Fintype.card B-Fintype.card I ∧
    ∀i:P,∀F:B→A→ℂ,
      Nodal.Ann (Sum.elim x (fun _:((Set.range p)ᶜ:Set B)=>Pi.single a0 1)) (Sum.elim y ys) (.inl i) F ↔
      Nodal.Ann x y i F ∧ (fun b=>F b a0)=M*ᵥ(c (fun b=>F b a0)):=by
  classical
  obtain ⟨c,ys,one,two,_⟩:=u2_exactly_b_minus_f_real_second_marks_for_same_F1355 M p hp
  refine ⟨c,ys,one,?_,?_⟩
  · calc
      _ = Fintype.card B-Fintype.card (Set.range p):=Fintype.card_compl_set (Set.range p)
      _ = _ := by rw [Fintype.card_range p]
  · intro i F
    constructor
    · intro all
      refine ⟨⟨fun h=>all.1 (.inl h),all.2.1,all.2.2⟩,(two _).mp ?_⟩
      intro j
      simpa [Pi.single_apply,ite_mul] using all.1 (.inr j)
    · rintro ⟨old,r⟩
      refine ⟨?_,old.2.1,old.2.2⟩
      rintro (l|j)
      · exact old.1 l
      · simpa [Pi.single_apply,ite_mul] using (two _).mpr r j
#print axioms u2_small_d_all_extra_original_marks_iff_same_source1356
end
end RectangularH3.Gale
