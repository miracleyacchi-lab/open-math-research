import FBV4LocalOriginalTemplateV5_2039

/- SOURCE ONLY, alternate local repair of the existing floor Pair6 V7.
No new mathematical construction or rank scan. Exact original d=0
singleton source free matrix; literal row-label equivalence replaces
the unavailable Fin.castIso, and matrix product read precedes
additive simp. Same original V4LocalWitness 6, no changed type. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

theorem v4_local_pair6_free:V4LocalWitness 6 := by
  classical
  let D:V4LocalFactors 6:={
    X:=fun o a=>if a.val=o.val+6 then 1 else 0
    Y:=fun _ _=>1
    RX:=fun _ _=>0
    RY:=fun _ _=>1
    sameX:=by
      intro l l' _ h
      have h0:(false:Bool)=true:=h
      cases h0
    sameY:=by
      intro l l' b b' _ _ h
      have h0:(false:Bool)=true:=h
      cases h0 }
  let row:LU 6≃LOsrc 6:={
    toFun:=fun i=>⟨i.val,by
      have hi:i.val<19:=i.isLt
      change i.val<19
      exact hi⟩
    invFun:=fun o=>⟨o.val,by
      have ho:o.val<19:=o.isLt
      change o.val<19
      exact ho⟩
    left_inv:=fun i=>Fin.ext rfl
    right_inv:=fun o=>Fin.ext rfl }
  have aRead (o:LOsrc 6) (i:LU 6):v4localA 6 D o i=if o=row i then 1 else 0:=by
    change (if (v4localFreeA 6 i).val=o.val+6 then (1:ℂ) else 0)*1=_
    have hv:(v4localFreeA 6 i).val=6+i.val:=by
      change 6+i.val/1=6+i.val
      rw [Nat.div_one]
    rw [hv,mul_one]
    have eq:6+i.val=o.val+6 ↔ o=row i :=by
      constructor
      · intro h
        apply Fin.ext
        change o.val=i.val
        omega
      · intro h
        have z:=congrArg Fin.val h
        change o.val=i.val at z
        omega
    exact if_congr eq rfl rfl
  unfold V4LocalWitness
  refine ⟨D,?_⟩
  apply augmentMatrix_surjective
  intro T
  let X:Matrix (LU 6) (LD 6) ℂ:=fun i j=>T (row i) j
  have hmul:v4localA 6 D * X=T:=by
    funext o j
    change (∑i:LU 6,v4localA 6 D o i * X i j)=T o j
    simp only [aRead]
    rw [Finset.sum_eq_single (row.symm o)]
    · simp [X]
    · intro i _ hn
      have ne:o≠row i:=by
        intro eq
        apply hn
        apply row.injective
        rw [row.apply_symm_apply]
        exact eq.symm
      simp [ne]
    · simp
  refine ⟨X,0,fun _=>0,?_⟩
  rw [hmul]
  simp only [Matrix.zero_mul,add_zero,zero_smul,Finset.sum_const_zero]

#print axioms v4_local_pair6_free
end
end RectangularH3.FBOriginalV24
