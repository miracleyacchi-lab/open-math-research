import FBSameMarkedActualOntoV3_2039
import FBSameMarked27LayoutV2_2039
import FBSameMarkedFlattenV2_2039
import FBV4LocalOriginalTemplateV5_2039
import FBV4SubfamilyIntoFullLocal

/- Exact SAME original local pair 8, from structural grouped common
   polynomial interpolation, not its original fixed numerical rank.
   Every selected source row, radial row and direction is read back into
   the actual standard V.4 pair template. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
namespace SM27Local
local notation "L" => SM27.exactLayout
local notation "P" => (8:Fin 19)

def rowE:SMFree 27⊕Fin 15≃LOsrc P:=smRowEquiv L
def dstE:Fin 27×Fin 4≃LD P:=smFlat4 27
def freeE:SMFree 27→LU P:=smFlat3 21
def radE:SMRad 78→LP P:=smRadLabel 78
def corrE:SMCorr 27 78 15→LCorr P
  | .inl (l,b)=>.inl (l,b)
  | .inr (g,i)=>.inr (.inl ⟨((SM27.exactLayout).base g,i),by rfl⟩)

def factors (z:SMVar 27 78 15→ℂ):V4LocalFactors P where
  X:=fun l i=>eval z (smX L l i)
  Y:=fun l b=>eval z (smY L l b)
  RX:=fun l i=>eval z (smX L l i)
  RY:=fun l b=>eval z (smY L l b)
  sameX:=by
    intro l l' e _
    have h:l=l':=Fin.ext e
    rw [h]
  sameY:=by
    intro l l' b b' e e' _
    have h:l=l':=Fin.ext e
    have hb:b=b':=Fin.ext e'
    rw [h,hb]

theorem freeA_read (u:SMFree 27):v4localFreeA P (freeE u)=smTailA L u.1:=by
  apply Fin.ext
  change 6+(u.1.val*3+u.2.val)/3=6+u.1.val
  have h:=u.2.isLt
  omega
theorem freeB_read (u:SMFree 27):v4localFreeB P (freeE u)=smOrdB u.2:=by
  apply Fin.ext
  change 1+(u.1.val*3+u.2.val)%3=u.2.val+1
  have h:=u.2.isLt
  omega
theorem dstA_read (ab:Fin 27×Fin 4):v4localRecvA P (dstE ab)=ab.1:=by
  apply Fin.ext
  change (ab.1.val*4+ab.2.val)/4=ab.1.val
  have h:=ab.2.isLt
  omega
theorem dstB_read (ab:Fin 27×Fin 4):v4localRecvB P (dstE ab)=ab.2:=by
  apply Fin.ext
  change (ab.1.val*4+ab.2.val)%4=ab.2.val
  have h:=ab.2.isLt
  omega

theorem aRead (z:SMVar 27 78 15→ℂ) (r:SMFree 27⊕Fin 15) (u:SMFree 27):
    smActualFree L z r u=v4localA P (factors z) (rowE r) (freeE u):=by
  rw [v4localA,freeA_read u,freeB_read u]
  change eval z (smX L (smRowEquiv L r) (smTailA L u.1)*smY L (smRowEquiv L r) (smOrdB u.2))=_
  exact map_mul _ _ _

theorem bRead (z:SMVar 27 78 15→ℂ) (r:SMRad 78) (ab:Fin 27×Fin 4):
    smActualRadial L z r ab=v4localB P (factors z) (radE r) (dstE ab):=by
  rcases r with l|u0
  · have h:(radE (.inl l)).val<v4lNr P:=l.isLt
    rw [v4localB,dif_pos h,dstA_read ab,dstB_read ab]
    change eval z (smX L l ab.1*smY L l ab.2)=_
    exact map_mul _ _ _
  · cases u0
    have h:¬(radE (.inr ())).val<v4lNr P:=by decide
    rw [v4localB,dif_neg h]
    change eval z (MvPolynomial.C (if ab.1=smMarkA L ∧ ab.2=0 then (1:ℂ) else 0))=
      if ab.1.val*4+ab.2.val=0 then 1 else 0
    rw [MvPolynomial.eval_C]
    have e:ab.1=smMarkA L ∧ ab.2=0 ↔ ab.1.val*4+ab.2.val=0:=by
      constructor
      · rintro ⟨ha,hb⟩
        simp [ha,hb,smMarkA]
      · intro hz
        constructor <;> apply Fin.ext
        · change ab.1.val=0
          omega
        · change ab.2.val=0
          omega
    by_cases he:ab.1=smMarkA L ∧ ab.2=0
    · have h1:(if ab.1=smMarkA L ∧ ab.2=0 then (1:ℂ) else 0)=1:=if_pos he
      have h2:(if ab.1.val*4+ab.2.val=0 then (1:ℂ) else 0)=1:=if_pos (e.mp he)
      exact h1.trans h2.symm
    · have h1:(if ab.1=smMarkA L ∧ ab.2=0 then (1:ℂ) else 0)=0:=if_neg he
      have h2:(if ab.1.val*4+ab.2.val=0 then (1:ℂ) else 0)=0:=if_neg (fun hz=>he (e.mpr hz))
      exact h1.trans h2.symm

theorem cRead (z:SMVar 27 78 15→ℂ) (h:SMCorr 27 78 15)
    (r:SMFree 27⊕Fin 15) (ab:Fin 27×Fin 4):
    smGroupCorr (smSeat L) (smActualVel L z) h r ab=
      v4localCorr P (factors z) (corrE h) (rowE r) (dstE ab):=by
  classical
  rcases h with ⟨l,b⟩|⟨g,i⟩
  · have er:r=smSeat L (.inl (l,b)) ↔ rowE r=l:=by
      change r=(smRowEquiv L).symm l ↔ smRowEquiv L r=l
      constructor
      · intro h
        rw [h,Equiv.apply_symm_apply]
      · intro h
        apply (smRowEquiv L).injective
        rw [Equiv.apply_symm_apply]
        exact h
    have left:smGroupCorr (smSeat L) (smActualVel L z) (.inl (l,b)) r ab =
      (if r=smSeat L (.inl (l,b)) then eval z (smX L l ab.1*MvPolynomial.C (if ab.2=b then (1:ℂ) else 0)) else 0):=rfl
    have raw:v4localCorr P (factors z) (corrE (.inl (l,b))) (rowE r) (dstE ab)=
      (if rowE r=l then eval z (smX L l (v4localRecvA P (dstE ab)))*(if v4localRecvB P (dstE ab)=b then (1:ℂ) else 0) else 0):=by
      have lab : corrE (.inl (l,b))=(.inl (l,b):LCorr P):=by rfl
      rw [lab]
      by_cases he:rowE r=l
      · simp [v4localCorr,he,factors]
      · simp [v4localCorr,he]
    have right:v4localCorr P (factors z) (corrE (.inl (l,b))) (rowE r) (dstE ab)=
      (if rowE r=l then eval z (smX L l ab.1)*(if ab.2=b then (1:ℂ) else 0) else 0):=by
      rw [raw,dstA_read ab,dstB_read ab]
      exact congrArg (fun v:ℂ=>if rowE r=l then eval z (smX L l ab.1)*v else 0)
        (congrArg (fun d:Decidable (ab.2=b)=>@ite ℂ (ab.2=b) d 1 0) (Subsingleton.elim _ _))
    rw [left,right]
    by_cases hs:r=smSeat L (.inl (l,b))
    · have ht:=er.mp hs
      rw [if_pos hs,if_pos ht,map_mul,MvPolynomial.eval_C]
    · have ht:rowE r≠l:=fun h=>hs (er.mpr h)
      rw [if_neg hs,if_neg ht]
  · have er:r=smSeat L (.inr (g,i)) ↔ rowE r=(SM27.exactLayout).base g:=by
      change r=(.inr g:SMFree 27⊕Fin 15) ↔ smRowEquiv L r=(SM27.exactLayout).base g
      constructor
      · intro h
        subst r
        rfl
      · intro h
        apply (smRowEquiv L).injective
        exact h
    have left:smGroupCorr (smSeat L) (smActualVel L z) (.inr (g,i)) r ab =
      (if r=smSeat L (.inr (g,i)) then eval z (MvPolynomial.C (if ab.1=i then (1:ℂ) else 0)*smYg L g ab.2) else 0):=rfl
    have raw:v4localCorr P (factors z) (corrE (.inr (g,i))) (rowE r) (dstE ab)=
      (if rowE r=(SM27.exactLayout).base g then (if v4localRecvA P (dstE ab)=i then (1:ℂ) else 0)*eval z (smY L ((SM27.exactLayout).base g) (v4localRecvB P (dstE ab))) else 0):=by
      have lab : corrE (.inr (g,i))=(.inr (.inl ⟨((SM27.exactLayout).base g,i),by rfl⟩):LCorr P):=by rfl
      rw [lab]
      by_cases he:rowE r=(SM27.exactLayout).base g
      · simp [v4localCorr,he,factors]
        rfl
      · simp [v4localCorr,he]
    have right:v4localCorr P (factors z) (corrE (.inr (g,i))) (rowE r) (dstE ab)=
      (if rowE r=(SM27.exactLayout).base g then (if ab.1=i then (1:ℂ) else 0)*eval z (smY L ((SM27.exactLayout).base g) ab.2) else 0):=by
      rw [raw,dstA_read ab,dstB_read ab]
      exact congrArg (fun v:ℂ=>if rowE r=(SM27.exactLayout).base g then v*eval z (smY L ((SM27.exactLayout).base g) ab.2) else 0)
        (congrArg (fun d:Decidable (ab.1=i)=>@ite ℂ (ab.1=i) d 1 0) (Subsingleton.elim _ _))
    rw [left,right]
    by_cases hs:r=smSeat L (.inr (g,i))
    · have ht:=er.mp hs
      rw [if_pos hs,if_pos ht,map_mul,MvPolynomial.eval_C,smY,(SM27.exactLayout).base_group]
    · have ht:rowE r≠(SM27.exactLayout).base g:=fun h=>hs (er.mpr h)
      rw [if_neg hs,if_neg ht]

theorem actual_same_pair : V4LocalWitness P:=by
  obtain ⟨z,h⟩:=smActualSame_onto L
  refine ⟨factors z,?_⟩
  exact v4_actual_subfamily_into_full rowE dstE freeE radE corrE
    (v4localA P (factors z)) (v4localB P (factors z)) (v4localCorr P (factors z))
    (smActualFree L z) (smActualRadial L z) (smGroupCorr (smSeat L) (smActualVel L z))
    (aRead z) (bRead z) (cRead z)
    (augmentMatrix_formula_of_surjective _ _ _ h)

#print axioms actual_same_pair
end SM27Local
end
end RectangularH3.FBOriginalV24
