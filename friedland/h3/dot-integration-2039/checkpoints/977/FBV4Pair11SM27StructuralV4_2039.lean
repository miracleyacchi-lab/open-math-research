import FBSM27MarkedSingletonSourceV2_2039
import FBSameMarkedFlattenV2_2039
import FBV4LocalOriginalTemplateV5_2039
import FBV4SubfamilyIntoFullLocal

namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
noncomputable section
namespace SM27Pair11
open SM27Singleton

local notation "L" => SM27.exactLayout
local notation "P" => (11:Fin 19)
local notation "Q" => (4:Nat)

theorem hq:Q≤4:=by decide

def rowE:SMFree 27⊕Fin 15≃LOsrc P:=smRowEquiv L
def dstE:Fin 27≃LD P:=Equiv.refl (Fin 27)
def freeE:SMFree 27→LU P:=smFlat3 21
def radE:Unselected (receiverSel hq)→LP P:=radialEquiv hq

def b0:LBdst P:=⟨0,by decide +kernel⟩
def corrE (h:Fin 15×Fin Q):LCorr P:=.inl (selectedLabel hq h,b0)

def factors:V4LocalFactors P where
  X:=fun l i=>eval sourceEval (smX L l i)
  Y:=fun l b=>eval sourceEval (smY L l b)
  RX:=fun l j=>if j.val=(((radialEquiv hq).symm l).val).val then 1 else 0
  RY:=fun _ _=>1
  sameX:=by intro l l' e hs;cases hs
  sameY:=by intro l l' b b' e e' hs;cases hs

theorem freeA_read (u:SMFree 27):v4localFreeA P (freeE u)=smTailA L u.1:=by
  apply Fin.ext
  change 6+(u.1.val*3+u.2.val)/3=6+u.1.val
  have h:=u.2.isLt
  omega

theorem freeB_read (u:SMFree 27):v4localFreeB P (freeE u)=smOrdB u.2:=by
  apply Fin.ext
  change 1+(u.1.val*3+u.2.val)%3=u.2.val+1
  omega

theorem recvA_read (j:Fin 27):v4localRecvA P (dstE j)=j:=by
  apply Fin.ext
  change j.val/1=j.val
  rw [Nat.div_one]

theorem recvB_read (j:Fin 27):v4localRecvB P (dstE j)=b0:=by
  apply Fin.ext
  change j.val%1=0
  omega

theorem aRead (r:SMFree 27⊕Fin 15) (u:SMFree 27):
    smActualFree L sourceEval r u=v4localA P factors (rowE r) (freeE u):=by
  rw [v4localA,freeA_read u,freeB_read u]
  change eval sourceEval (smX L (smRowEquiv L r) (smTailA L u.1)*
    smY L (smRowEquiv L r) (smOrdB u.2))=_
  exact map_mul _ _ _

theorem bRead (u:Unselected (receiverSel hq)) (j:Fin 27):
    (receiverRadial (K:=ℂ) (receiverSel hq)).transpose u j=
      v4localB P factors (radE u) (dstE j):=by
  have h:(radE u).val<v4lNr P:=(radE u).isLt
  have he:(⟨(radE u).val,h⟩:LOdst P)=radE u:=Fin.ext rfl
  rw [v4localB,dif_pos h,he,recvA_read j]
  change (if j=u.val then (1:ℂ) else 0)=
    (if j.val=(((radialEquiv hq).symm (radialEquiv hq u)).val).val then 1 else 0)*1
  rw [Equiv.symm_apply_apply,mul_one]
  by_cases heq:j=u.val
  · have hz:j.val=u.val.val:=congrArg Fin.val heq
    rw [if_pos heq,if_pos hz]
  · have hz:j.val≠u.val.val:=fun eq=>heq (Fin.ext eq)
    rw [if_neg heq,if_neg hz]

theorem cRead (h:Fin 15×Fin Q) (r:SMFree 27⊕Fin 15) (j:Fin 27):
    smGroupCorr (selectedSeat hq) (selectedVel hq) h r j=
      v4localCorr P factors (corrE h) (rowE r) (dstE j):=by
  classical
  have er:r=selectedSeat hq h ↔ rowE r=selectedLabel hq h:=by
    change r=(smRowEquiv L).symm (selectedLabel hq h) ↔
      smRowEquiv L r=selectedLabel hq h
    constructor
    · intro eq
      rw [eq,Equiv.apply_symm_apply]
    · intro eq
      apply (smRowEquiv L).injective
      rw [Equiv.apply_symm_apply]
      exact eq
  have lab:corrE h=(.inl (selectedLabel hq h,b0):LCorr P):=rfl
  by_cases hs:r=selectedSeat hq h
  · have ht:=er.mp hs
    have left:smGroupCorr (selectedSeat hq) (selectedVel hq) h r j=
        selectedVel hq h j:=by
      simp only [smGroupCorr,if_pos hs]
    have right:v4localCorr P factors (corrE h) (rowE r) (dstE j)=
        selectedVel hq h j:=by
      rw [lab,v4localCorr,if_pos ht,recvA_read j,recvB_read j,if_pos rfl,mul_one]
      rfl
    exact left.trans right.symm
  · have ht:rowE r≠selectedLabel hq h:=fun e=>hs (er.mpr e)
    have left:smGroupCorr (selectedSeat hq) (selectedVel hq) h r j=0:=by
      simp only [smGroupCorr,if_neg hs]
    have right:v4localCorr P factors (corrE h) (rowE r) (dstE j)=0:=by
      rw [lab]
      simp only [v4localCorr,if_neg ht]
    exact left.trans right.symm

theorem actual_marked_singleton : V4LocalWitness P:=by
  classical
  let _ :Fintype (Unselected (receiverSel hq)):=Fintype.ofFinite _
  refine ⟨factors,?_⟩
  exact v4_actual_subfamily_into_full rowE dstE freeE radE corrE
    (v4localA P factors) (v4localB P factors) (v4localCorr P factors)
    (smActualFree L sourceEval) (receiverRadial (K:=ℂ) (receiverSel hq)).transpose
    (smGroupCorr (selectedSeat hq) (selectedVel hq))
    aRead bRead cRead
    (augmentMatrix_formula_of_surjective _ _ _ (markedSingletonAmbient_onto hq))

#print axioms actual_marked_singleton
end SM27Pair11
end
end RectangularH3.FBOriginalV24
