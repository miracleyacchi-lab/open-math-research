import FBV4LocalOriginalTemplateV5_2039
import FBV4LocalSelectedIntoFull

/- All original singleton SOURCE + SAME RECEIVER local witnesses are
   symbolic: true ordinary A velocities alone are a full literal matrix
   basis at y=1. The common actual radial rank is supplied separately.
   Covers exact original pairs4/7/13/18 (pair4 accepted rank retained). -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

theorem v4_same_singleton_local (p:Fin 19) (same:v4lsame p=true)
    (single:(v4lt p).width=1):V4LocalWitness p := by
  classical
  let D:V4LocalFactors p:=⟨fun _ _=>0,fun _ _=>1,fun _ _=>0,fun _ _=>1,
    fun _ _ _ _=>rfl,fun _ _ _ _ _ _ _=>rfl⟩
  let corr:(LOsrc p×LD p)→LCorr p:=fun q=>.inr (.inl ⟨(q.1,v4localRecvA p q.2),same⟩)
  let C0:(LOsrc p×LD p)→Matrix (LOsrc p) (LD p) ℂ:=fun q l j=>if l=q.1∧j=q.2 then 1 else 0
  have recvInj:Function.Injective (v4localRecvA p):=by
    intro i j h
    apply Fin.ext
    have z:=congrArg Fin.val h
    change i.val/(v4lt p).width=j.val/(v4lt p).width at z
    rwa [single,Nat.div_one,Nat.div_one] at z
  have read:∀h,C0 h=v4localCorr p D (corr h):=by
    rintro ⟨o,j⟩
    ext l d
    by_cases hl:l=o <;> by_cases hd:d=j
    · subst l;subst d;simp [C0,v4localCorr,D,corr]
    · have ne:v4localRecvA p d≠v4localRecvA p j:=fun h=>hd (recvInj h)
      simp [C0,v4localCorr,D,corr,hl,hd,ne]
    · simp [C0,v4localCorr,D,corr,hl]
    · simp [C0,v4localCorr,D,corr,hl]
  refine ⟨D,?_⟩
  apply v4_selected_into_full_ambient (v4localA p D) (v4localB p D) (v4localCorr p D)
    (v4localA p D) (v4localB p D) C0 corr rfl rfl read
  intro T
  refine ⟨0,0,fun h=>T h.1 h.2,?_⟩
  ext o j
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single (o,j)]
  · simp [C0]
  · rintro ⟨o',j'⟩ _ ne
    have h:¬(o=o'∧j=j'):=fun h=>ne (Prod.ext h.1.symm h.2.symm)
    simp [C0,h]
  · simp

theorem v4_local_pair4_same:V4LocalWitness 4 :=v4_same_singleton_local 4 (by decide +kernel) (by decide +kernel)
theorem v4_local_pair7_same:V4LocalWitness 7 :=v4_same_singleton_local 7 (by decide +kernel) (by decide +kernel)
theorem v4_local_pair13_same:V4LocalWitness 13 :=v4_same_singleton_local 13 (by decide +kernel) (by decide +kernel)
theorem v4_local_pair18_same:V4LocalWitness 18 :=v4_same_singleton_local 18 (by decide +kernel) (by decide +kernel)

#print axioms v4_same_singleton_local
#print axioms v4_local_pair4_same
#print axioms v4_local_pair7_same
#print axioms v4_local_pair13_same
#print axioms v4_local_pair18_same
end
end RectangularH3.FBOriginalV24
