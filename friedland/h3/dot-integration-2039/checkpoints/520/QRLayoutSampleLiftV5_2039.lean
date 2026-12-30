import QRLayoutPhysicalLabelsV5_2039

/- One actual global polynomial factor specialization realizing a local
   ordered-pair witness. Equal physical blocks use the exact same
   ordinary labels and factor arrays; distinct block labels disjoint.
   The true target row equivalence uses actual Cartesian coordinates. -/
namespace RectangularH3.FAOriginalQR2039
open Matrix MvPolynomial RectangularH3.FBOriginalV24
noncomputable section
variable {a b r k u:ℕ} (L:QRLayout2039 a b r k u)
variable (hk:2≤k) (hf:∀i,0<L.width i-qrMarked2039 i) (i j:QRBlock k u)
local notation "p" => qrLayoutPairSpec2039 L hk hf i j
local notation "AE" => qrLayoutPairAE2039 L hk i j
local notation "OS" => qrPairSrcOrd2039 L hk hf i j
local notation "OD" => qrPairDstOrd2039 L hk hf i j
local notation "BS" => qrLocalCol2039 L i
local notation "BD" => qrLocalCol2039 L j
local notation "OSE" => qrPairSrcOrdE2039 L hk hf i j
local notation "ODE" => qrPairDstOrdE2039 L hk hf i j
local notation "BSE" => qrPairSrcBE2039 L hk hf i j
local notation "BDE" => qrPairDstBE2039 L hk hf i j
local notation "Var" => BlockFactorVars (qrOrdLabels2039 L) (Fin a) (Fin b)

theorem qrLayoutSameB2039 (hs:qrlsame p=true)
    (v:QRLBsrc2039 p) (w:QRLBdst2039 p) (eq:v.val=w.val):BS v=BD w:=by
  have ij:i=j:=of_decide_eq_true hs
  subst j
  have h:v=w:=Fin.ext eq
  rw [h]

theorem qrLayoutOrdValuesAgree2039 (o:qrOrdLabels2039 L) (hi:qrBlockO2039 L o=i) (hj:qrBlockO2039 L o=j):
    ((qrPairSrcOrdE2039 L hk hf i j).symm ⟨o,hi⟩).val=((qrPairDstOrdE2039 L hk hf i j).symm ⟨o,hj⟩).val:=by
  have eq:i=j:=hi.symm.trans hj
  cases eq
  rfl

theorem qrLayoutBValuesAgree2039 (b0:Fin b) (bi:qrBlockB2039 L b0=i) (bj:qrBlockB2039 L b0=j):
    ((qrPairSrcBE2039 L hk hf i j).symm ⟨b0,bi⟩).val=((qrPairDstBE2039 L hk hf i j).symm ⟨b0,bj⟩).val:=by
  have eq:i=j:=bi.symm.trans bj
  cases eq
  rfl

theorem qrLayoutPairSample2039 (D:QRLocalFactors2039 p):
    ∃ x:Var→ℂ,
      (∀l a,eval x (qrXPoly2039 L (OS l) (AE a))=D.X l a) ∧
      (∀l b,eval x (qrYPoly2039 L (OS l) (BS b))=D.Y l b) ∧
      (∀l a,eval x (qrXPoly2039 L (OD l) (AE a))=D.RX l a) ∧
      (∀l b,eval x (qrYPoly2039 L (OD l) (BD b))=D.RY l b) := by
  classical
  let Xi:BlockOrdinary (qrBlockO2039 L) i→Fin a→ℂ:=
    fun o a0=>D.X ((OSE).symm o) ((AE).symm a0)
  let Yi:BlockOrdinary (qrBlockO2039 L) i→BlockColumn (qrBlockB2039 L) i→ℂ:=
    fun o b0=>D.Y ((OSE).symm o) ((BSE).symm b0)
  let Xj:BlockOrdinary (qrBlockO2039 L) j→Fin a→ℂ:=
    fun o a0=>D.RX ((ODE).symm o) ((AE).symm a0)
  let Yj:BlockOrdinary (qrBlockO2039 L) j→BlockColumn (qrBlockB2039 L) j→ℂ:=
    fun o b0=>D.RY ((ODE).symm o) ((BDE).symm b0)
  have xs (o:qrOrdLabels2039 L) (hi:qrBlockO2039 L o=i) (hj:qrBlockO2039 L o=j):
      Xi ⟨o,hi⟩=Xj ⟨o,hj⟩:=by
    have ij:i=j:=hi.symm.trans hj
    funext a0
    have e := qrLayoutOrdValuesAgree2039 L hk hf i j o hi hj
    have h:qrlsame p=true:=by simp [qrlsame,qrLayoutPairSpec2039,ij]
    exact congrFun (D.sameX _ _ e h) ((AE).symm a0)
  have ys (o:qrOrdLabels2039 L) (b0:Fin b)
      (hi:qrBlockO2039 L o=i) (hj:qrBlockO2039 L o=j)
      (bi:qrBlockB2039 L b0=i) (bj:qrBlockB2039 L b0=j):
      Yi ⟨o,hi⟩ ⟨b0,bi⟩=Yj ⟨o,hj⟩ ⟨b0,bj⟩:=by
    have ij:i=j:=hi.symm.trans hj
    have e := qrLayoutOrdValuesAgree2039 L hk hf i j o hi hj
    have eb := qrLayoutBValuesAgree2039 L hk hf i j b0 bi bj
    have h:qrlsame p=true:=by simp [qrlsame,qrLayoutPairSpec2039,ij]
    exact D.sameY _ _ _ _ e eb h
  obtain ⟨x,hx,hy,hxr,hyr⟩:=block_pair_polynomial_lift
    (qrBlockO2039 L) (qrBlockB2039 L) i j Xi Yi Xj Yj xs ys
  refine ⟨x,?_,?_,?_,?_⟩
  · intro l a0
    simpa [qrXPoly2039,qrPairSrcOrd2039,Xi] using hx (OSE l) (AE a0)
  · intro l b0
    have g := hy (OSE l) (BSE b0)
    change eval x (qrYPoly2039 L (OS l) (BS b0))=D.Y ((OSE).symm (OSE l)) ((BSE).symm (BSE b0)) at g
    have gg : eval x (qrYPoly2039 L (OS l) (BS b0))=D.Y l ((BSE).symm (BSE b0)) := by simpa only [Equiv.symm_apply_apply] using g
    exact gg.trans (congrArg (D.Y l) (Equiv.symm_apply_apply (BSE) b0))
  · intro l a0
    simpa [qrXPoly2039,qrPairDstOrd2039,Xj] using hxr (ODE l) (AE a0)
  · intro l b0
    have g := hyr (ODE l) (BDE b0)
    change eval x (qrYPoly2039 L (OD l) (BD b0))=D.RY ((ODE).symm (ODE l)) ((BDE).symm (BDE b0)) at g
    have gg : eval x (qrYPoly2039 L (OD l) (BD b0))=D.RY l ((BDE).symm (BDE b0)) := by simpa only [Equiv.symm_apply_apply] using g
    exact gg.trans (congrArg (D.RY l) (Equiv.symm_apply_apply (BDE) b0))

def qrPairTaggedProducts2039 :
    BlockOrdinary (qrBlockO2039 L) i×(Fin a×BlockColumn (qrBlockB2039 L) j) ≃
      TaggedRows (qrRowTag2039 L) (i,j) where
  toFun z:=⟨(z.1.val,(z.2.1,z.2.2.val)),Prod.ext z.1.property z.2.2.property⟩
  invFun z:=(⟨z.val.1,congrArg Prod.fst z.property⟩,
      (z.val.2.1,⟨z.val.2.2,congrArg Prod.snd z.property⟩))
  left_inv _:=rfl
  right_inv _:=rfl

def qrPairTarget2039 (d:QRLD2039 p):Fin a×Fin b:=
  (AE (qrlocalRecvA p d),BD (qrlocalRecvB p d))

theorem qrPairTarget_inj2039 : Function.Injective (qrPairTarget2039 L hk hf i j):=by
  intro v w h
  apply qrLocalRecv_inj2039 p
  exact Prod.ext ((AE).injective (congrArg Prod.fst h))
    (qrLocalCol_inj2039 L j (congrArg Prod.snd h))

def qrPairRowE2039 : QRLOsrc2039 p×QRLD2039 p≃TaggedRows (qrRowTag2039 L) (i,j):=
  ((OSE).prodCongr ((qrLocalRecvE2039 p).trans ((AE).prodCongr BDE))).trans
    (qrPairTaggedProducts2039 L i j)

theorem qrPairRowE_read2039 (o:QRLOsrc2039 p) (d:QRLD2039 p):
    (qrPairRowE2039 L hk hf i j (o,d)).val=
      (OS o,qrPairTarget2039 L hk hf i j d):=rfl

#print axioms qrLayoutSameB2039
#print axioms qrLayoutPairSample2039
#print axioms qrPairTarget_inj2039
#print axioms qrPairRowE_read2039
end
end RectangularH3.FAOriginalQR2039
