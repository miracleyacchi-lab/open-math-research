import FBV4DistinctPair1OriginalCoordsV4_2039

namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

theorem dp1OrigCorrRead2039 (point:DP1Var2039→ℂ) (h:DP1Corr2039):
    (dp1ActualC2039 point h).submatrix dp1OrigSrcEquiv2039 dp1OrigD2039=
      v4localCorr 1 (dp1OrigFactors2039 point) (dp1OrigCorrLabel2039 h):=by
  classical
  ext l j
  rcases h with ⟨l',b⟩|⟨t,b⟩|⟨i,c,b⟩|⟨c,a⟩
  · have eq:dp1OrigSrcEquiv2039 l=l'↔l=dp1OrigSrcEquiv2039.symm l':=by
      constructor
      · intro h;rw [←h,Equiv.symm_apply_apply]
      · intro h;rw [h,Equiv.apply_symm_apply]
    change (if dp1OrigSrcEquiv2039 l=l' then (if (dp1OrigD2039 j).2=b then
        dp1XVal2039 point l' (dp1OrigD2039 j).1 else 0) else 0)=
      (if l=dp1OrigSrcEquiv2039.symm l' then dp1XVal2039 point (dp1OrigSrcEquiv2039
        (dp1OrigSrcEquiv2039.symm l')) (dp1OrigD2039 j).1*
          (if (dp1OrigD2039 j).2=b then 1 else 0) else 0)
    rw [Equiv.apply_symm_apply]
    by_cases hl:dp1OrigSrcEquiv2039 l=l'
    · have hr:=eq.mp hl
      rw [if_pos hl,if_pos hr]
      by_cases hb:(dp1OrigD2039 j).2=b
      · simp only [if_pos hb,mul_one]
      · simp only [if_neg hb,mul_zero]
    · have hr:l≠dp1OrigSrcEquiv2039.symm l':=fun z=>hl (eq.mpr z)
      rw [if_neg hl,if_neg hr]
  · let pb:LPrivate 1:=.inr (t,⟨0,by decide⟩)
    have lab:dp1OrigCorrLabel2039 (.inr (.inl (t,b)))=.inr (.inr (.inl (pb,b))):=rfl
    rw [lab,v4localCorr]
    have ea:v4localPrivateA 1 pb=dp1TailLift2039 t:=by apply Fin.ext;rfl
    have eb:v4localPrivateB 1 pb=(0:DP1B2039):=by apply Fin.ext;rfl
    have eo:v4localPrivateOwner 1 pb=(0:DP1A2039):=by apply Fin.ext;rfl
    rw [ea,eb,eo]
    change (if (dp1OrigD2039 j).1=0 ∧ (dp1OrigD2039 j).2=b then
      dp1XVal2039 point (dp1OrigSrcEquiv2039 l) (dp1TailLift2039 t)*
        dp1YVal2039 point (dp1OrigSrcEquiv2039 l) 0 else 0)=
      (dp1XVal2039 point (dp1OrigSrcEquiv2039 l) (dp1TailLift2039 t)*
        dp1YVal2039 point (dp1OrigSrcEquiv2039 l) 0)*
          (if (dp1OrigD2039 j).1=0 ∧ (dp1OrigD2039 j).2=b then 1 else 0)
    split <;> simp
  · let pb:LPrivate 1:=.inl (i,c)
    have lab:dp1OrigCorrLabel2039 (.inr (.inr (.inl (i,c,b))))=.inr (.inr (.inl (pb,b))):=rfl
    rw [lab,v4localCorr]
    have ea:v4localPrivateA 1 pb=dp1MarkLift2039 i:=by apply Fin.ext;rfl
    have eb:v4localPrivateB 1 pb=dp1OrdLift2039 c:=by
      apply Fin.ext
      change 1+c.val=c.val+1
      omega
    have eo:v4localPrivateOwner 1 pb=dp1MarkLift2039 i:=by apply Fin.ext;rfl
    rw [ea,eb,eo]
    change (if (dp1OrigD2039 j).1=dp1MarkLift2039 i ∧ (dp1OrigD2039 j).2=b then
      dp1XVal2039 point (dp1OrigSrcEquiv2039 l) (dp1MarkLift2039 i)*
        dp1YVal2039 point (dp1OrigSrcEquiv2039 l) (dp1OrdLift2039 c) else 0)=
      (dp1XVal2039 point (dp1OrigSrcEquiv2039 l) (dp1MarkLift2039 i)*
        dp1YVal2039 point (dp1OrigSrcEquiv2039 l) (dp1OrdLift2039 c))*
          (if (dp1OrigD2039 j).1=dp1MarkLift2039 i ∧ (dp1OrigD2039 j).2=b then 1 else 0)
    split <;> simp
  · let pb:LPrivate 1:=.inl (⟨1,by decide⟩,c)
    have good:(v4lt 1).marked=1 ∧ (v4localPrivateOwner 1 pb).val=v4lCp 1:=by
      change (1:Nat)=1 ∧ 1=1
      exact ⟨rfl,rfl⟩
    have lab:dp1OrigCorrLabel2039 (.inr (.inr (.inr (c,a))))=.inr (.inr (.inr ⟨(pb,a),good⟩)):=rfl
    rw [lab,v4localCorr]
    have ea:v4localPrivateA 1 pb=(1:DP1A2039):=by apply Fin.ext;rfl
    have eb:v4localPrivateB 1 pb=dp1OrdLift2039 c:=by
      apply Fin.ext
      change 1+c.val=c.val+1
      omega
    rw [ea,eb]
    have eq:((dp1OrigD2039 j).2=0)↔(dp1OrigD2039 j).2.val=0:=by
      constructor
      · intro h
        exact congrArg Fin.val h
      · intro h
        apply Fin.ext
        exact h
    change (if (dp1OrigD2039 j).1=a ∧ (dp1OrigD2039 j).2=0 then
      dp1XVal2039 point (dp1OrigSrcEquiv2039 l) 1*dp1YVal2039 point (dp1OrigSrcEquiv2039 l) (dp1OrdLift2039 c) else 0)=
      (dp1XVal2039 point (dp1OrigSrcEquiv2039 l) 1*dp1YVal2039 point (dp1OrigSrcEquiv2039 l) (dp1OrdLift2039 c))*
        (if (dp1OrigD2039 j).1=a ∧ (dp1OrigD2039 j).2.val=0 then 1 else 0)
    by_cases hj:(dp1OrigD2039 j).1=a ∧ (dp1OrigD2039 j).2=0
    · have hj':(dp1OrigD2039 j).1=a ∧ (dp1OrigD2039 j).2.val=0:=⟨hj.1,eq.mp hj.2⟩
      rw [if_pos hj,if_pos hj',mul_one]
    · have hj':¬((dp1OrigD2039 j).1=a ∧ (dp1OrigD2039 j).2.val=0):=fun h=>hj ⟨h.1,eq.mpr h.2⟩
      rw [if_neg hj,if_neg hj',mul_zero]


#print axioms dp1OrigCorrRead2039
end
end RectangularH3.FBOriginalV24
