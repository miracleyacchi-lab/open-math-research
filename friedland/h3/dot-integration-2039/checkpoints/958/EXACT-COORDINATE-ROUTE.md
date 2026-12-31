# FB original marked-source to singleton receiver 10/11 — shorter same-layout route, source-only

Exact physical scope: pair10/11 have a=27, same=false, source marked4/h29/mark1, N=78 ordinary products, U=63 true free tail×nonmark B cells; receiver unmarked width1, target dimension D=27, height q=3 or4, P=27−q true complement radials. Same ordinary labels as the actual SM27 source grouping: 15 groups (five per B color), each size5/6, N−15=63 nonbase rows. A source ordinary-B correction may use any true ordinary l, receiver width1 forces B coordinate0. No private A/B, no same-block A correction, no receiver marks. This construction reuses accepted SM27 grouping / same free-kernel normalization, avoiding old unaccepted FBVariableGroupKernel→FBMarkedSourceColoredKernel→FBMarkedSourceUniformActualV2 chain and avoiding all rank recomputation. Pair8 SM27 metadata (actual once parent checks) is only shape-specific dependency.

Mathematics: choose four distinct nonbase labels in each real contiguous group, pick(g,e)=base(g)−4+e for e<4. All lie in own group (size≥5). For free tail parameters use exactly the existing smFreeEval (one own free basis at every nonbase row); put ordinary Y=f_color, mark B component0 (same free specialization). For source X marked coordinates0..3, set one selected true label pick(g,e) to have coordinate e=1, other nonbase label values0. The actual base X follows existing smX formula (marked sums minus true nonbases); no arbitrary normal. For selected label pick(g,e), X projected to first q≤4 coordinates is e_e. Actual free matrix is unchanged because it reads only tail A≥6 and nonmark B. Thus accepted smActualFree_normal yields qrGroupFree×actual onto free factor F. Receiver coordinate radials cover complement of first q A coordinates. For each source group, actual ordinary B velocities at its q selected physical labels give the missing q unit coordinates modulo real receiver radials. Any target first fill selected q coordinates, then real complementary radials. Existing smGroup_ambient_surj yields full physical augmentation. A single actual source tuple works simultaneously for both q=3,4 (scalar source unchanged). This is not use of SAME receiver velocities; only genuine ordinary B allowed for distinct singleton.

## Generic coordinate group target helper (first independent small module)

This lemma can also be independently useful. It consumes only already accepted grouped target definition and coordinate receiver kernel. No new matrix rank lemma or row kernel. Exact sum proof selecting actual (g,e), then real complement via receiver_coordinate_kernel.

File FBSMGroupedCoordinateTarget2039.lean:
```lean
import FBSameMarkedGroupAlgebraV3_2039
import FBCoordinateReceiverQuotientV3

namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

variable {K U G D E : Type*} [Field K]
variable [Fintype U] [Fintype G] [Fintype D] [Fintype E]
variable [DecidableEq U] [DecidableEq G] [DecidableEq D]

theorem smGroupTarget_coordinate_onto2039 (sel:E↪D)
    (groupU:U→G) (seat:G×E→U⊕G) (v:G×E→D→K)
    (hseat:∀h,smGroupOf groupU (seat h)=h.1)
    (hread:∀h e,v h (sel e)=if e=h.2 then 1 else 0):
    letI:Fintype (Unselected sel):=Fintype.ofFinite _
    ∀g:G,Function.Surjective
      (smGroupTarget groupU seat (receiverRadial (K:=K) sel).transpose v g).mulVec:=by
  classical
  let _ :Fintype (Unselected sel):=Fintype.ofFinite _
  intro g t
  let l:G×E→K:=fun h=>if h.1=g then t (sel h.2) else 0
  let w:D→K:=fun d=>∑h:G×E,
    (if smGroupOf groupU (seat h)=g then v h d else 0)*l h
  have hw (e:E):w (sel e)=t (sel e):=by
    change (∑h:G×E,(if smGroupOf groupU (seat h)=g then v h (sel e) else 0)*l h)=_
    rw [Finset.sum_eq_single (g,e)]
    · rw [hseat,if_pos rfl,hread,if_pos rfl]
      simp [l]
    · intro h _ ne
      by_cases hg:h.1=g
      · have he:e≠h.2:=fun eq=>ne (Prod.ext hg eq.symm)
        rw [hseat,if_pos hg,hread,if_neg he,zero_mul]
      · rw [hseat,if_neg hg,zero_mul]
    · simp
  have hker:(receiverSelect (K:=K) sel).mulVec (fun d=>t d-w d)=0:=by
    funext e
    rw [receiverSelect_mulVec,hw,sub_self]
    rfl
  obtain ⟨y,hy⟩:=receiver_coordinate_kernel sel (fun d=>t d-w d) hker
  refine ⟨Sum.elim y l,?_⟩
  funext d
  change (∑h:Unselected sel⊕(G×E),
    smGroupTarget groupU seat (receiverRadial sel).transpose v g d h*Sum.elim y l h)=t d
  rw [Fintype.sum_sum_type]
  change (∑p:Unselected sel,receiverRadial sel d p*y p)+w d=t d
  have hd:=congrFun hy d
  change (∑p:Unselected sel,receiverRadial sel d p*y p)=t d-w d at hd
  rw [hd,sub_add_cancel]

#print axioms smGroupTarget_coordinate_onto2039
end
end RectangularH3.FBOriginalV24
```

This source is candidate-only. For strict linter if the generic theorem has unused section assumptions (DecidableEq U certainly likely, Fintype U too since group target only reads labels), explicit omit/remove unused instances rather than suppress. smGroupTarget definition itself only takes DecidableEq G and D; it does not need Fintype U, so prefer omit [Fintype U] [DecidableEq U] in if inferred linter. If use of if e=h.2 is before classical, include [DecidableEq E] in variable declaration; actual proof classical anyway. In this generic helper hker's rw may close via rfl, if so remove final rfl (goal shape exact). These are local elaboration/lint checks, not mathematical gaps. No actual execution by subagent.

Further fixed source and exact original bridges to be appended.

Before first actual generic coordinate target check, use the precise section assumptions `variable [Fintype G] [Fintype D] [Fintype E]` and `variable [DecidableEq G] [DecidableEq D] [DecidableEq E]` (drop unused U instances). In hker, use explicit `change (receiverSelect (K:=K) sel).mulVec (fun d=>t d-w d) e=0` after `funext e`, then only `rw [receiverSelect_mulVec,hw,sub_self]` with no appended rfl to avoid no-goals. This is a proactive exact local syntax correction of the source candidate, no actual run.

## Fixed SM27 common actual source (second module, exact same grouping)

File FBSM27MarkedSingletonSource2039.lean imports accepted SM27 layout V2 once available and actual same free-normal theory. The first 60 metadata picks are actual existing source labels, not computed rank. Same z for q=3 or4.

```lean
import FBSameMarked27LayoutV2_2039
import FBSameMarkedActualMatrixV3_2039
import FBSMGroupedCoordinateTarget2039

namespace RectangularH3.FBOriginalV24.SM27Singleton
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

local notation "L" => SM27.exactLayout

theorem base_four : ∀ g:Fin 15,4≤(SM27.base g).val:=by
  decide +kernel

def pick (g:Fin 15) (e:Fin 4):Fin 78:=⟨(SM27.base g).val-4+e.val,by
  have h:=base_four g
  have hb:=(SM27.base g).isLt
  have he:=e.isLt
  omega⟩

theorem pick_group : ∀ (g:Fin 15) (e:Fin 4),SM27.group (pick g e)=g:=by
  decide +kernel

theorem pick_nonbase (g:Fin 15) (e:Fin 4):pick g e≠SM27.base g:=by
  intro h
  have z:=congrArg Fin.val h
  change (SM27.base g).val-4+e.val=(SM27.base g).val at z
  have h0:=base_four g
  have he:=e.isLt
  omega

theorem pick_injective (g:Fin 15):Function.Injective (pick g):=by
  intro e f h
  apply Fin.ext
  have z:=congrArg Fin.val h
  change (SM27.base g).val-4+e.val=(SM27.base g).val-4+f.val at z
  omega

def sourceEval : SMVar 27 78 15→ℂ
  | .inl _=>0
  | .inr (l,i)=>if h:i.val<4 then
      if l=pick (SM27.group l) ⟨i.val,h⟩ then 1 else 0
    else smFreeEval L (.inr (l,i))

theorem source_tail_read (l:Fin 78) (i:Fin 27) (hi:¬i.val<4):
    sourceEval (.inr (l,i))=smFreeEval L (.inr (l,i)):=by
  simp only [sourceEval,dif_neg hi]

theorem source_free_eq :
    (smAfreePoly L).map (MvPolynomial.eval sourceEval)=
      (smAfreePoly L).map (MvPolynomial.eval (smFreeEval L)):=by
  ext u v
  change eval sourceEval (smX L ((SM27.exactLayout).freeLabel u) (smTailA L v.1)*
      smY L ((SM27.exactLayout).freeLabel u) (smOrdB v.2))=
    eval (smFreeEval L) (smX L ((SM27.exactLayout).freeLabel u) (smTailA L v.1)*
      smY L ((SM27.exactLayout).freeLabel u) (smOrdB v.2))
  simp only [map_mul,smX_free,MvPolynomial.eval_X]
  have hb:smOrdB v.2≠0:=by
    intro h
    have z:=congrArg Fin.val h
    change v.2.val+1=0 at z
    omega
  simp only [smY,smYg,if_neg hb,MvPolynomial.eval_C]
  have hi:¬(smTailA L v.1).val<4:=by
    change ¬6+v.1.val<4
    omega
  rw [source_tail_read _ _ hi]

theorem source_free_onto :
    Function.Surjective ((smAfreePoly L).map (MvPolynomial.eval sourceEval)).mulVec:=by
  rw [source_free_eq]
  exact smFreeSample_onto L

theorem source_pick_read (g:Fin 15) (e f:Fin 4):
    eval sourceEval (smX L (pick g e) ⟨f.val,by omega⟩)=
      if f=e then 1 else 0:=by
  have hnb:pick g e≠(SM27.exactLayout).base ((SM27.exactLayout).group (pick g e)):=by
    change pick g e≠SM27.base (SM27.group (pick g e))
    rw [pick_group]
    exact pick_nonbase g e
  rw [smX,if_neg hnb,MvPolynomial.eval_X]
  have hi:(⟨f.val,by omega⟩:Fin 27).val<4:=f.isLt
  simp only [sourceEval,dif_pos hi]
  change (if pick g e=pick (SM27.group (pick g e)) f then (1:ℂ) else 0)=_
  rw [pick_group]
  by_cases h:f=e
  · subst f
    simp
  · have hn:pick g e≠pick g f:=fun he=>h ((pick_injective g he).symm)
    simp [hn,h]

def receiverSel {q:Nat} (hq:q≤4):Fin q↪Fin 27:=
  Fin.castLEEmb (by omega)

def selectedLabel {q:Nat} (hq:q≤4) (h:Fin 15×Fin q):Fin 78:=
  pick h.1 (Fin.castLEEmb hq h.2)

def selectedSeat {q:Nat} (hq:q≤4) (h:Fin 15×Fin q):SMFree 27⊕Fin 15:=
  (smRowEquiv L).symm (selectedLabel hq h)

def selectedVel {q:Nat} (hq:q≤4) (h:Fin 15×Fin q) (i:Fin 27):ℂ:=
  eval sourceEval (smX L (selectedLabel hq h) i)

theorem selectedSeat_read {q:Nat} (hq:q≤4) (h:Fin 15×Fin q):
    smGroupOf (smGroupU L) (selectedSeat hq h)=h.1:=by
  rw [smRowGroup_read]
  change SM27.group ((smRowEquiv L) ((smRowEquiv L).symm (selectedLabel hq h)))=h.1
  rw [Equiv.apply_symm_apply]
  exact pick_group h.1 (Fin.castLEEmb hq h.2)

theorem selectedVel_read {q:Nat} (hq:q≤4) (h:Fin 15×Fin q) (e:Fin q):
    selectedVel hq h (receiverSel hq e)=if e=h.2 then 1 else 0:=by
  calc
    _=if Fin.castLEEmb hq e=Fin.castLEEmb hq h.2 then 1 else 0:=
      source_pick_read h.1 (Fin.castLEEmb hq h.2) (Fin.castLEEmb hq e)
    _=_:=if_congr ⟨(Fin.castLEEmb hq).injective,
      fun he=>congrArg (Fin.castLEEmb hq) he⟩ rfl rfl

theorem markedSingletonAmbient_onto {q:Nat} (hq:q≤4):
    letI:Fintype (Unselected (receiverSel hq)):=Fintype.ofFinite _
    Function.Surjective (augmentMatrix (smActualFree L sourceEval)
      (receiverRadial (K:=ℂ) (receiverSel hq)).transpose
      (smGroupCorr (selectedSeat hq) (selectedVel hq))).mulVec:=by
  classical
  let _ :Fintype (Unselected (receiverSel hq)):=Fintype.ofFinite _
  rw [smActualFree_normal]
  exact smGroup_ambient_surj (smGroupU L) (selectedSeat hq)
    (receiverRadial (K:=ℂ) (receiverSel hq)).transpose (selectedVel hq)
    ((smAfreePoly L).map (MvPolynomial.eval sourceEval)) source_free_onto
    (smGroupTarget_coordinate_onto2039 (receiverSel hq) (smGroupU L)
      (selectedSeat hq) (selectedVel hq) (selectedSeat_read hq) (selectedVel_read hq))

def radialEquiv {q:Nat} (hq:q≤4):Unselected (receiverSel hq)≃Fin (27-q):=by
  classical
  let _ :Fintype (Unselected (receiverSel hq)):=Fintype.ofFinite _
  have h:=Fintype.card_congr (receiverCoordEquiv (receiverSel hq))
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin];omega)

#print axioms pick_group
#print axioms pick_nonbase
#print axioms pick_injective
#print axioms source_tail_read
#print axioms source_free_eq
#print axioms source_free_onto
#print axioms source_pick_read
#print axioms selectedSeat_read
#print axioms selectedVel_read
#print axioms markedSingletonAmbient_onto
#print axioms radialEquiv
end
end RectangularH3.FBOriginalV24.SM27Singleton
```

This source does not require a new proof of any matrix kernel, common generic open, or external numerical rank. The actual free factor is the same accepted smFreeSample specialization except marked coordinates (which cannot enter tail×ordinary B free matrix). Source coordinates satisfying the marked-singleton selected row proof are entirely real existing labels. If tiny source lint occurs, fix exact local goal and preserve actual source; no direct-defeq retry on whole augmentation.

## Exact original local bridge pair10 (third module), pair11 is identical literal specialization

File FBV4Pair10SM27Structural2039.lean. Copy once for pair11 using precisely namespace SM27Pair10→SM27Pair11 and P/Q constants 10→11,3→4; all other physical dimensions unchanged, original actual receiver radials are 24/23. No additional generic theory or rank calculation.

```lean
import FBSM27MarkedSingletonSource2039
import FBSameMarkedFlattenV2_2039
import FBV4LocalOriginalTemplateV5_2039
import FBV4SubfamilyIntoFullLocal

namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
noncomputable section
namespace SM27Pair10
open SM27Singleton

local notation "L" => SM27.exactLayout
local notation "P" => (10:Fin 19)
local notation "Q" => (3:Nat)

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
  RX:=fun l j=>if j=((radialEquiv hq).symm l).val then 1 else 0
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
    (if j=((radialEquiv hq).symm (radialEquiv hq u)).val then 1 else 0)*1
  rw [Equiv.symm_apply_apply,mul_one]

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
      rw [lab]
      simp [v4localCorr,ht,recvA_read j,recvB_read j,factors,selectedVel]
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
end SM27Pair10
end
end RectangularH3.FBOriginalV24
```

Expected FQNs SM27Pair10.actual_marked_singleton : V4LocalWitness 10, SM27Pair11.actual_marked_singleton : V4LocalWitness 11. Evidence-dependent actual slot only after generic / fixed source passes. If literal bRead rw leaves duplicate Fin/Decidable wrapper equality, use exact scalar separate branch reads (accepted Pair02/Structural0/EntriesV4), no whole augmentation type conversion. cRead has direct actual ordinary label, both marks and true support only; if simplify leaves one Decidable wrapper, explicit outer split with ht and equivalent condition is accepted precedent. No need for private conditions. Same physical geometry and proof across both q values.

Optional runner: existing QR offer actual runner exact W/QG/QS overlays covers all new Mathlib/group imports; strict/type/K/typeK per module, shared lock, source and SHA checks. The generic coordinate target module can be checked before SM27 metadata because it has no SM27 dependency. No actual run in this note.
