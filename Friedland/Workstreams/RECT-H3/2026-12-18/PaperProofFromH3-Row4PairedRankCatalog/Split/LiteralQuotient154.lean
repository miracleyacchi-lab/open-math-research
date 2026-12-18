import ClearedPivot154
import PacketQuotient

/-! The prescribed, denominator-free head matrix is an actual quotient
on the open where its head minor is nonzero. Its entries remain
polynomial and are not replaced by a separately chosen complement. -/
namespace RectangularH3.SmallWide.Split154
open RectangularH3.Packet Matrix
noncomputable section

variable {b s : ℕ}

/-- Complete a prescribed annihilator using its exact dimension.
The original quotient matrix F is preserved throughout. -/
theorem quotientSplit_of_annihilator
    (U : Matrix (Fin s) (Fin b) ℂ) (F : Matrix (Fin b) (Fin (b-s)) ℂ)
    (hUF : U*F=0) (hu : Function.Surjective U.mulVec) (hf : Function.Injective F.mulVec) :
    QuotientSplit U F := by
  let A := U.toLin'
  let B := F.toLin'
  have hA : Function.Surjective A := hu
  have hB : Function.Injective B := hf
  have hAB : A.comp B=0 := by
    change U.toLin'.comp F.toLin'=0
    rw [← Matrix.toLin'_mul,hUF,map_zero]
  have hInc : LinearMap.range B ≤ LinearMap.ker A := by
    rintro _ ⟨v,rfl⟩
    exact DFunLike.congr_fun hAB v
  have hDim : Module.finrank ℂ (LinearMap.ker A) = b-s := by
    have h := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hA,finrank_top,Module.finrank_pi,Module.finrank_pi,
      Fintype.card_fin,Fintype.card_fin] at h
    omega
  have hEq : LinearMap.range B = LinearMap.ker A := by
    apply Submodule.eq_of_le_of_finrank_le hInc
    rw [hDim,LinearMap.finrank_range_of_inj hB,Module.finrank_pi,Fintype.card_fin]
  obtain ⟨L,hL⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hB)
  obtain ⟨T,hT⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  obtain ⟨Z,hZ⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  let W := LinearMap.id-T.comp A
  have hW (v : Fin b → ℂ) : W v ∈ LinearMap.range B := by
    rw [hEq]
    change A (v-T (A v))=0
    rw [map_sub,show A (T (A v)) = A v from DFunLike.congr_fun hT (A v),sub_self]
  let L' := Z.comp (W.codRestrict (LinearMap.range B) hW)
  refine ⟨hUF,⟨LinearMap.toMatrix' L,?_⟩,
    ⟨LinearMap.toMatrix' T,LinearMap.toMatrix' L',?_⟩⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    exact hL
  · apply Matrix.toLin'.injective
    rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',
      Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    refine LinearMap.ext fun v => ?_
    change T (A v)+B (L' v)=v
    have hv : B (L' v)=W v :=
      congrArg Subtype.val (DFunLike.congr_fun hZ (W.codRestrict (LinearMap.range B) hW v))
    rw [hv]
    change T (A v)+(v-T (A v))=v
    exact add_sub_cancel _ _

variable (E : Fin s ⊕ Fin (b-s) ≃ Fin b)

def pivotBlock (U : Matrix (Fin s) (Fin b) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  U.submatrix id (fun i => E (.inl i))

def restBlock (U : Matrix (Fin s) (Fin b) ℂ) : Matrix (Fin s) (Fin (b-s)) ℂ :=
  U.submatrix id (fun i => E (.inr i))

def literalHeadQuotient (U : Matrix (Fin s) (Fin b) ℂ) :
    Matrix (Fin b) (Fin (b-s)) ℂ :=
  (clearedHead (pivotBlock E U) (restBlock E U)).submatrix E.symm id

theorem literalHeadQuotient_killed (U : Matrix (Fin s) (Fin b) ℂ) : U*literalHeadQuotient E U=0 := by
  ext i j
  change (∑ v, U i v * literalHeadQuotient E U v j)=0
  rw [← E.sum_comp,Fintype.sum_sum_type]
  have h := congrFun (congrFun (clearedHead_killed (pivotBlock E U) (restBlock E U)) i) j
  simpa only [literalHeadQuotient,Matrix.submatrix_apply,E.symm_apply_apply,id_eq,pivotBlock,restBlock,
    Matrix.add_apply,Matrix.mul_apply,Matrix.zero_apply] using h

theorem pivot_surjective (U : Matrix (Fin s) (Fin b) ℂ) (hA : (pivotBlock E U).det≠0) :
    Function.Surjective U.mulVec := by
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hA.isUnit)
  intro v
  obtain ⟨w,hw⟩ := hsurj v
  refine ⟨(fun i => Sum.elim w (fun _ => 0) (E.symm i)),?_⟩
  funext i
  change (∑ j, U i j * Sum.elim w (fun _ => 0) (E.symm j))=v i
  rw [← E.sum_comp,Fintype.sum_sum_type]
  simpa only [E.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,mul_zero,Finset.sum_const_zero,add_zero,
    Matrix.mulVec_apply_eq_sum,pivotBlock,Matrix.submatrix_apply,id_eq] using congrFun hw i

theorem literalHeadQuotient_coordinate (U : Matrix (Fin s) (Fin b) ℂ) (v : Fin (b-s) → ℂ)
    (i : Fin (b-s)) :
    (literalHeadQuotient E U).mulVec v (E (.inr i))=(pivotBlock E U).det * v i := by
  have hrow (j : Fin (b-s)) :
      (literalHeadQuotient E U) (E (.inr i)) j =
        (pivotBlock E U).det*(1 : Matrix (Fin (b-s)) (Fin (b-s)) ℂ) i j := by
    change clearedHead (pivotBlock E U) (restBlock E U) (E.symm (E (.inr i))) j = _
    rw [E.symm_apply_apply]
    rfl
  change (∑ j, (literalHeadQuotient E U) (E (.inr i)) j*v j)=_
  simp_rw [hrow,mul_assoc]
  rw [← Finset.mul_sum]
  have he := congrFun (Matrix.one_mulVec v) i
  change (∑ j, (1 : Matrix (Fin (b-s)) (Fin (b-s)) ℂ) i j * v j) = v i at he
  rw [he]

theorem literalHeadQuotient_split (U : Matrix (Fin s) (Fin b) ℂ) (hA : (pivotBlock E U).det≠0) :
    QuotientSplit U (literalHeadQuotient E U) := by
  apply quotientSplit_of_annihilator U (literalHeadQuotient E U) (literalHeadQuotient_killed E U)
    (pivot_surjective E U hA)
  intro v w h
  funext i
  have hi := congrFun h (E (.inr i))
  rw [literalHeadQuotient_coordinate,literalHeadQuotient_coordinate] at hi
  exact mul_left_cancel₀ hA hi

#print axioms quotientSplit_of_annihilator
#print axioms literalHeadQuotient_split
end
end RectangularH3.SmallWide.Split154
