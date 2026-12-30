import FBSameMarkedActualOntoV3_2039
import FBSameMarked25LayoutV3_2039
import FBSameMarkedFlattenV2_2039
import FBV4LocalOriginalTemplateV5_2039
import FBV4SubfamilyIntoFullLocal

/- Exact SAME original local pair 0, from structural grouped common
   polynomial interpolation, not its original fixed numerical rank.
   Every selected source row, radial row and direction is read back into
   the actual standard V.4 pair template. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
namespace SM25Local
local notation "L" => SM25.exactLayout
local notation "P" => (0:Fin 19)

def rowE:SMFree 25⊕Fin 14≃LOsrc P:=smRowEquiv L
def dstE:Fin 25×Fin 4≃LD P:=smFlat4 25
def freeE:SMFree 25→LU P:=smFlat3 19
def radE:SMRad 71→LP P:=smRadLabel 71
def corrE:SMCorr 25 71 14→LCorr P
  | .inl (l,b)=>.inl (l,b)
  | .inr (g,i)=>.inr (.inl ⟨(L.base g,i),by rfl⟩)

def factors (z:SMVar 25 71 14→ℂ):V4LocalFactors P where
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

theorem freeA_read (u:SMFree 25):v4localFreeA P (freeE u)=smTailA L u.1:=by
  apply Fin.ext
  change 6+(u.1.val*3+u.2.val)/3=6+u.1.val
  have h:=u.2.isLt
  omega
theorem freeB_read (u:SMFree 25):v4localFreeB P (freeE u)=smOrdB u.2:=by
  apply Fin.ext
  change 1+(u.1.val*3+u.2.val)%3=u.2.val+1
  have h:=u.2.isLt
  omega
theorem dstA_read (ab:Fin 25×Fin 4):v4localRecvA P (dstE ab)=ab.1:=by
  apply Fin.ext
  change (ab.1.val*4+ab.2.val)/4=ab.1.val
  have h:=ab.2.isLt
  omega
theorem dstB_read (ab:Fin 25×Fin 4):v4localRecvB P (dstE ab)=ab.2:=by
  apply Fin.ext
  change (ab.1.val*4+ab.2.val)%4=ab.2.val
  have h:=ab.2.isLt
  omega

theorem aRead (z:SMVar 25 71 14→ℂ) (r:SMFree 25⊕Fin 14) (u:SMFree 25):
    smActualFree L z r u=v4localA P (factors z) (rowE r) (freeE u):=by
  rw [v4localA,freeA_read u,freeB_read u]
  change eval z (smX L (smRowEquiv L r) (smTailA L u.1)*smY L (smRowEquiv L r) (smOrdB u.2))=_
  exact map_mul _ _ _

theorem bRead (z:SMVar 25 71 14→ℂ) (r:SMRad 71) (ab:Fin 25×Fin 4):
    smActualRadial L z r ab=v4localB P (factors z) (radE r) (dstE ab):=by
  rcases r with l|unit
  · have h:(radE (.inl l)).val<v4lNr P:=l.isLt
    rw [v4localB,dif_pos h,dstA_read ab,dstB_read ab]
    change eval z (smX L l ab.1*smY L l ab.2)=_
    exact map_mul _ _ _
  · cases unit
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
    rw [e]

theorem cRead (z:SMVar 25 71 14→ℂ) (h:SMCorr 25 71 14)
    (r:SMFree 25⊕Fin 14) (ab:Fin 25×Fin 4):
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
    by_cases same:r=smSeat L (.inl (l,b))
    · have same':rowE r=l:=er.mp same
      rw [smGroupCorr,if_pos same]
      change eval z (smX L l ab.1*MvPolynomial.C (if ab.2=b then 1 else 0))=
        if rowE r=l then (factors z).X l (v4localRecvA P (dstE ab))*
          (if v4localRecvB P (dstE ab)=b then 1 else 0) else 0
      rw [if_pos same',dstA_read ab,dstB_read ab,map_mul,MvPolynomial.eval_C]
      rfl
    · have same':rowE r≠l:=fun h=>same (er.mpr h)
      rw [smGroupCorr,if_neg same]
      change (0:ℂ)=if rowE r=l then
        (factors z).X l (v4localRecvA P (dstE ab))*
          (if v4localRecvB P (dstE ab)=b then 1 else 0) else 0
      rw [if_neg same']
  · have er:r=smSeat L (.inr (g,i)) ↔ rowE r=L.base g:=by
      change r=(.inr g:SMFree 25⊕Fin 14) ↔ smRowEquiv L r=L.base g
      constructor
      · intro h
        rw [h]
        rfl
      · intro h
        apply (smRowEquiv L).injective
        exact h
    by_cases same:r=smSeat L (.inr (g,i))
    · have same':rowE r=L.base g:=er.mp same
      rw [smGroupCorr,if_pos same]
      change eval z (MvPolynomial.C (if ab.1=i then 1 else 0)*smYg L g ab.2)=
        if rowE r=L.base g then
          (if v4localRecvA P (dstE ab)=i then 1 else 0)*
            eval z (smY L (L.base g) (v4localRecvB P (dstE ab))) else 0
      rw [if_pos same',dstA_read ab,dstB_read ab,smY,L.base_group,map_mul,MvPolynomial.eval_C]
    · have same':rowE r≠L.base g:=fun h=>same (er.mpr h)
      rw [smGroupCorr,if_neg same]
      change (0:ℂ)=if rowE r=L.base g then
        (if v4localRecvA P (dstE ab)=i then 1 else 0)*
          eval z (smY L (L.base g) (v4localRecvB P (dstE ab))) else 0
      rw [if_neg same']

theorem actual_same_pair : V4LocalWitness P:=by
  obtain ⟨z,h⟩:=smActualSame_onto L
  refine ⟨factors z,?_⟩
  exact v4_actual_subfamily_into_full rowE dstE freeE radE corrE
    (v4localA P (factors z)) (v4localB P (factors z)) (v4localCorr P (factors z))
    (smActualFree L z) (smActualRadial L z) (smGroupCorr (smSeat L) (smActualVel L z))
    (aRead z) (bRead z) (cRead z)
    (augmentMatrix_formula_of_surjective _ _ _ h)

#print axioms actual_same_pair
end SM25Local
end
end RectangularH3.FBOriginalV24
