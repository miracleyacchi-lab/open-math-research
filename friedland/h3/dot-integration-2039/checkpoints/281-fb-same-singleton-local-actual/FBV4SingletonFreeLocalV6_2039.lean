import FBV4LocalOriginalTemplateV5_2039

/- Original pair6, d=0: 19 true ordinary source singleton labels and 19
   true free A coordinates. The actual free-source product matrix is the
   identity, so no correction or rank computation is needed. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

theorem v4_local_pair6_free:V4LocalWitness 6 := by
  classical
  let D:V4LocalFactors 6:=⟨fun o a=>if a.val=o.val+6 then 1 else 0,fun _ _=>1,
    fun _ _=>0,fun _ _=>1,by intro l l' e h;cases h,by intro l l' b b' e f h;cases h⟩
  have aRead:v4localA 6 D=1 := by
    ext o i
    change (if (v4localFreeA 6 i).val=o.val+6 then (1:ℂ) else 0)*1 = if o=i then 1 else 0
    have hv:(v4localFreeA 6 i).val=6+i.val:=by
      change 6+i.val/1=6+i.val
      rw [Nat.div_one]
    rw [hv]
    by_cases h:o=i
    · subst o;simp [Nat.add_comm]
    · have ne:6+i.val≠o.val+6:=by intro eq;apply h;apply Fin.ext;omega
      simp [h,ne]
  refine ⟨D,?_⟩
  apply augmentMatrix_surjective
  intro T
  refine ⟨T,0,fun _=>0,?_⟩
  simp [aRead]

#print axioms v4_local_pair6_free
end
end RectangularH3.FBOriginalV24
