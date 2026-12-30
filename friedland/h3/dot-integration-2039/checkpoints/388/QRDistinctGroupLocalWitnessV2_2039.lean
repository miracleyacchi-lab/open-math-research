import QRLocalPairBasicReadsV2_2039
import QRGroupCommonTargetAmbientV2_2039
import QRGroupedActualSourceV2_2039
import FBV4SubfamilyIntoFullLocal

/- Exact local witness interface for the mathematical distinct-group
   construction. All ordinary source labels, target radial labels,
   free coordinates and correction labels map to the standardized
   original template. No independent artificial projected matrix. -/
namespace RectangularH3.FAOriginalQR2039
open Matrix MvPolynomial RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
variable (p:QRPairSpec2039)
local notation "A" => QRLA2039 p
local notation "Bs" => QRLBsrc2039 p
local notation "Bt" => QRLBdst2039 p
local notation "N" => QRLOsrc2039 p
local notation "U" => QRLU2039 p
local notation "P" => QRLPrivate2039 p
local notation "Q" => {h:P // (qrlt p).marked=1 ∧ (qrlocalPrivateOwner p h).val=qrlCp p}
local notation "D0" => A×Bt

def qrLocalTargetFixed2039 : Fin (qrlt p).marked ↪ D0 where
  toFun _ := (⟨qrlCp p,(qrl_shape_gates p).2.2.2.2.2.2.1⟩,⟨0,(qrl_shape_gates p).2.2.1⟩)
  inj' := by
    intro i j _
    have hi:=i.isLt
    have hj:=j.isLt
    have ht:=(qrl_shape_gates p).2.2.2.2.1
    exact Fin.ext (by omega)

def qrLocalTargetRadMap2039 : (Fin (qrlNr p)⊕Fin (qrlt p).marked) → QRLP2039 p
  | .inl l=>⟨l.val,by have h:=l.isLt;change l.val<qrlNr p+(qrlt p).marked;omega⟩
  | .inr l=>⟨qrlNr p+l.val,by have h:=l.isLt;change _<qrlNr p+(qrlt p).marked;omega⟩

def qrLocalGroupCell2039 (v:P):A×Bs:=(qrlocalPrivateA p v,qrlocalPrivateB p v)
def qrLocalGroupTarget2039 (_:Q):Bt:=⟨0,(qrl_shape_gates p).2.2.1⟩
variable {G:Type} [Fintype G] [DecidableEq G]
local notation "H0" => QRDistinctDir2039 U G A Bt P Q
local notation "Var" => qrTargetVars2039 (qrlNr p) A Bt

def qrLocalGroupFactors2039 (hs:qrlsame p=false) (oe:U⊕G≃N)
    (leaderCol:G→Bs) (support:G→Finset A) (assign:U→Option G) (x:Var→ℂ):
    QRLocalFactors2039 p where
  X l a:=qrActualGroupX2039 (qrlocalFreeA p) support assign (oe.symm l) a
  Y l b:=qrActualGroupY2039 (qrlocalFreeB p) leaderCol (oe.symm l) b
  RX l a:=x (.inl (l,a))
  RY l b:=x (.inr (l,b))
  sameX _ _ _ ht:=False.elim (by rw [hs] at ht; contradiction)
  sameY _ _ _ _ _ _ ht:=False.elim (by rw [hs] at ht; contradiction)

def qrLocalGroupCorrectionMap2039 (oe:U⊕G≃N):H0→QRLCorr2039 p
  | .inl ob=>.inl (oe ob.1,ob.2)
  | .inr (.inl pb)=>.inr (.inr (.inl pb))
  | .inr (.inr pa)=>.inr (.inr (.inr ⟨(pa.1.val,pa.2),pa.1.property⟩))

def qrLocalGroupCorr2039 (leaderCol:G→Bs) (support:G→Finset A) (assign:U→Option G):
    H0→Matrix (U⊕G) D0 ℂ:=
  qrDistinctCorrection2039
    (qrActualGroupX2039 (qrlocalFreeA p) support assign)
    (qrActualGroupY2039 (qrlocalFreeB p) leaderCol)
    (qrLocalGroupCell2039 p) (qrlocalPrivateOwner p) Subtype.val (qrLocalGroupTarget2039 p)

theorem qrLocalGroupTargetRead2039
    (hs:qrlsame p=false) (oe:U⊕G≃N)
    (leaderCol:G→Bs) (support:G→Finset A) (assign:U→Option G) (x:Var→ℂ)
    (l:Fin (qrlNr p)⊕Fin (qrlt p).marked) (d:D0):
    ((qrTargetRadialPoly2039 (qrLocalTargetFixed2039 p)).map (eval x)) l d=
      qrlocalB p (qrLocalGroupFactors2039 p hs oe leaderCol support assign x)
        (qrLocalTargetRadMap2039 p l) ((qrLocalRecvE2039 p).symm d) := by
  classical
  have ea:=congrArg Prod.fst (qrLocalRecvE_read2039 p d)
  have eb:=congrArg Prod.snd (qrLocalRecvE_read2039 p d)
  rcases l with l|l
  · have h:l.val<qrlNr p:=l.isLt
    simp [qrTargetRadialPoly2039,qrlocalB,qrLocalTargetRadMap2039,qrLocalGroupFactors2039,h,ea,eb]
  · let t:QRLD2039 p:=(qrLocalRecvE2039 p).symm d
    have hn:¬qrlNr p+l.val<qrlNr p:=by omega
    have eq:d=qrLocalTargetFixed2039 p l↔t.val=qrlCp p*(qrlt p).width:=by
      rw [←qrLocalMarkedCell2039 p t]
      simp [qrLocalTargetFixed2039,t,ea,eb,Prod.ext_iff,Fin.ext_iff]
    by_cases h:d=qrLocalTargetFixed2039 p l
    · have h' := eq.mp h
      simp [qrTargetRadialPoly2039,qrlocalB,qrLocalTargetRadMap2039,h,h',hn,t]
    · have h':t.val≠qrlCp p*(qrlt p).width:=fun e=>h (eq.mpr e)
      simp [qrTargetRadialPoly2039,qrlocalB,qrLocalTargetRadMap2039,h,h',hn,t]

theorem qrLocalGroupCorrRead2039
    (hs:qrlsame p=false) (oe:U⊕G≃N)
    (leaderCol:G→Bs) (support:G→Finset A) (assign:U→Option G) (x:Var→ℂ)
    (h:H0) (o:U⊕G) (d:D0):
    qrLocalGroupCorr2039 p leaderCol support assign h o d=
      qrlocalCorr p (qrLocalGroupFactors2039 p hs oe leaderCol support assign x)
        (qrLocalGroupCorrectionMap2039 p oe h) (oe o) ((qrLocalRecvE2039 p).symm d) := by
  classical
  have ea:=congrArg Prod.fst (qrLocalRecvE_read2039 p d)
  have eb:=congrArg Prod.snd (qrLocalRecvE_read2039 p d)
  rcases h with ob|(pb|pa)
  · simp [qrLocalGroupCorr2039,qrDistinctCorrection2039,qrlocalCorr,qrLocalGroupFactors2039,
      qrLocalGroupCorrectionMap2039,ea,eb,oe.injective.eq_iff]
  · simp [qrLocalGroupCorr2039,qrDistinctCorrection2039,qrlocalCorr,qrLocalGroupFactors2039,
      qrLocalGroupCorrectionMap2039,qrLocalGroupCell2039,ea,eb]
  · simp [qrLocalGroupCorr2039,qrDistinctCorrection2039,qrlocalCorr,qrLocalGroupFactors2039,
      qrLocalGroupCorrectionMap2039,qrLocalGroupCell2039,qrLocalGroupTarget2039,ea,eb,Fin.ext_iff]

/-- Generic theorem used by literal physical group plans. Once all
    coordinate supports really yield the units of the original source
    projected correction range, and the receiver complement sizes fit,
    this is an actual local witness for the complete original template. -/
theorem qrDistinctGroupLocalWitness2039
    (hs:qrlsame p=false) (oe:U⊕G≃N)
    (leaderCol:G→Bs) (support:G→Finset A) (assign:U→Option G)
    (align:∀u g,assign u=some g→qrlocalFreeB p u=leaderCol g)
    (disj:∀u g,qrlocalFreeB p u=leaderCol g→qrlocalFreeA p u∉support g)
    (good:G→Finset D0)
    (cap:∀g,Nat.card {d:D0 // d∉good g ∧ d∉Set.range (qrLocalTargetFixed2039 p)}≤qrlNr p)
    (units:∀g (d:↥(good g)),qrGroupUnit2039 (K:=ℂ) g d.val∈LinearMap.range
      (qrGroupCorrLin2039 (qrGroupIncidence2039 assign) (qrLocalGroupCorr2039 p leaderCol support assign))) :
    QRLocalWitness2039 p := by
  classical
  let I:Matrix G U ℂ:=qrGroupIncidence2039 assign
  let C:=qrLocalGroupCorr2039 p leaderCol support assign
  obtain ⟨x,hx⟩:=qrGroupCommonTargetAmbient2039 I C (qrLocalTargetFixed2039 p) good cap units
  let D:=qrLocalGroupFactors2039 p hs oe leaderCol support assign x
  let B0:Matrix (Fin (qrlNr p)⊕Fin (qrlt p).marked) D0 ℂ :=
    (qrTargetRadialPoly2039 (qrLocalTargetFixed2039 p)).map (eval x)
  have aRead (o:U⊕G) (u:U):qrGroupFree2039 I o u=qrlocalA p D (oe o) u:=by
    have h:=qrActualGroupFree_read2039 (K:=ℂ) (qrlocalFreeA p) (qrlocalFreeB p)
      leaderCol support assign (qrLocalFree_inj2039 p) align disj o u
    simpa [qrlocalA,D,qrLocalGroupFactors2039,I] using h.symm
  have bRead (l:Fin (qrlNr p)⊕Fin (qrlt p).marked) (d:D0):
      B0 l d=qrlocalB p D (qrLocalTargetRadMap2039 p l) ((qrLocalRecvE2039 p).symm d):=
    qrLocalGroupTargetRead2039 p hs oe leaderCol support assign x l d
  have cRead (h:H0) (o:U⊕G) (d:D0):
      C h o d=qrlocalCorr p D (qrLocalGroupCorrectionMap2039 p oe h) (oe o) ((qrLocalRecvE2039 p).symm d):=
    qrLocalGroupCorrRead2039 p hs oe leaderCol support assign x h o d
  refine ⟨D,v4_actual_subfamily_into_full oe (qrLocalRecvE2039 p).symm id
    (qrLocalTargetRadMap2039 p) (qrLocalGroupCorrectionMap2039 p oe)
    (qrlocalA p D) (qrlocalB p D) (qrlocalCorr p D) (qrGroupFree2039 I) B0 C
    aRead bRead cRead (augmentMatrix_formula_of_surjective _ _ _ hx)⟩

#print axioms qrLocalGroupTargetRead2039
#print axioms qrLocalGroupCorrRead2039
#print axioms qrDistinctGroupLocalWitness2039
end
end RectangularH3.FAOriginalQR2039
