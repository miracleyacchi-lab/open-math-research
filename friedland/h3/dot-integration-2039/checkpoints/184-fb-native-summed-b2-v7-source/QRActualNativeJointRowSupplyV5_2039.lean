import QRActualNativeLambdaFixedFibreV3_2039
import FBActualFlexibleRowsSelectedV5_2039

/- SOURCE ONLY. Actual fixed-record all-q transport: specialize the joint
polynomial first in the record coordinates, use the original physical
all-q offer and common same-peak raw witness with F-independent true
terminal, THEN use original fixed-fibre lambda reach. Never combine
independently selected raw records and lambda matrices. -/
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := instFintypeMarkPairArm_sharp699 a b r
noncomputable local instance (K : Type) [Fintype K] [DecidableEq K] : Fintype (HighOff2227 K) := instFintypeHighOff2227OfDecidableEq_cycle703 K
noncomputable local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (HighRealRows2227 K R B) := instDecidableEqHighRealRows2227_cycle703 K R B
noncomputable local instance (K R B : Type) [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] : Fintype (HighRealRows2227 K R B) := instFintypeHighRealRows2227OfDecidableEq_cycle703 K R B

abbrev QRFullJointOutput2039 (E p D:ℕ) (K R B:Type) :=
  (HighRealRows2227 K R B×Fin E) ⊕ (Fin D×(Fin p→Fin E))

/-- This literal common physical incidence is the input to the dependent
    finite shared-cell chart. All intersections are in the same ambient
    enlarged space and actual shared cells annihilate both owners. -/
def QRNativeJointIncidence2039 {E p D r τ:ℕ} {K R B:Type}
    (mark:K↪Fin r) (x:QRFullJointOutput2039 E p D K R B→ℂ):Prop :=
  ∃ (A:Matrix (HighRealRows2227 K R B) (Fin E) ℂ)
    (Z:Submodule ℂ (Fin E→ℂ)) (C:Fin r→Submodule ℂ (Fin E→ℂ))
    (F:Matrix (Fin E) (Fin p) ℂ) (lam:Fin D→(Fin p→Fin E)→ℂ) (g:ℕ),
    finrank ℂ Z=p ∧ range F.mulVecLin=Z ∧
    (∀i,C i≤Z) ∧ (∀i,finrank ℂ ↥(C i)=g) ∧
    (∀s:Fin τ↪Fin r,(⊤⊓⨅i,C (s i))=⊥) ∧
    (∀i:K,∀b:B,∀z∈C (mark i),A.mulVec z (.inl (i,b))=0) ∧
    (∀i:K,∀a:R,∀z∈C (mark i),A.mulVec z (.inr (.inl (a,i)))=0) ∧
    (∀ij:HighOff2227 K,∀z∈C (mark ij.val.1),A.mulVec z (.inr (.inr ij))=0) ∧
    (∀ij:HighOff2227 K,∀z∈C (mark ij.val.2),A.mulVec z (.inr (.inr ij))=0) ∧
    (∀d,∑s:Fin p→Fin E,lam d s*(F.submatrix s id).det=0) ∧
    x=Sum.elim (fun t=>A t.1 t.2) (fun t=>lam t.1 t.2)

/-- Orthogonality of an actual row in the real owner image and a
vector in the corresponding literal transposed kernel. This purely
linear algebra step consumes the independently accepted FB actual
private/shared owner range proofs, avoiding any new raw K unfolding. -/
theorem qrActualRowRangeAnnihilates2039 {E L:Type}
    [Fintype E] [Fintype L]
    (T:Matrix E L ℂ) (row z:E→ℂ)
    (hrow:row∈range T.mulVecLin) (hz:z∈ker T.transpose.mulVecLin):
    ∑e,row e*z e=0 := by
  obtain ⟨x,hx⟩:=hrow
  have hzero:T.transpose.mulVec z=0:=hz
  calc
    _ = ∑e:E,(∑l:L,T e l*x l)*z e := by
      change (∑e:E,row e*z e)=∑e:E,(T.mulVecLin x) e*z e
      rw [hx]
    _ = ∑l:L,x l*(∑e:E,T e l*z e) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _hl
      apply Finset.sum_congr rfl
      intro e _he
      ring
    _ = 0 := by
      have vanish(l:L):(∑e:E,T e l*z e)=0:=congrFun hzero l
      simp only [vanish,mul_zero,Finset.sum_const_zero]

/-- Original all-q physical record on same enlarged peak, with both
    owner incidences and all t intersections zero, and original fixed
    raw-fibre lambda reach. The hypotheses include exactly the orbit
    seed (still main actual physical producer obligation). -/
theorem qrActualNativeJointRowSupply2039
    {a b c r τ mu p0 w p:ℕ} {K R B:Type}
    [Fintype K] [Fintype R] [Fintype B]
    [DecidableEq K] [DecidableEq R] [DecidableEq B]
    (hr:0<r) (hab:r≤a*b) (hcr:c≤r)
    (ht:0<τ) (ta:τ≤a) (tb:τ≤b)
    (mass:a*b-r≤τ*(a+b-2-τ+1)) (rL:τ+2≤a+b)
    (room:a*b-r+(τ+1)≤r) (bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ) (pc:p0≤c) (wp:w≤p) (pe:p≤a*b-r)
    (fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,
      ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),
      ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),
      ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (mark:K↪Fin r)
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark)
    (q:MvPolynomial (QRFullJointOutput2039 (a*b-r) p (1+r*w-c*p) K R B) ℂ) (hq:q≠0):
    ∃ (A:Matrix (HighRealRows2227 K R B) (Fin (a*b-r)) ℂ)
      (Z:Submodule ℂ (Fin (a*b-r)→ℂ)) (C:Fin r→Submodule ℂ (Fin (a*b-r)→ℂ))
      (F:Matrix (Fin (a*b-r)) (Fin p) ℂ) (lam:Fin (1+r*w-c*p)→(Fin p→Fin (a*b-r))→ℂ),
      finrank ℂ Z=p ∧ range F.mulVecLin=Z ∧
      (∀i,C i≤Z) ∧ (∀i,finrank ℂ ↥(C i)=p-w) ∧
      (∀s:Fin τ↪Fin r,(⊤⊓⨅i,C (s i))=⊥) ∧
      (∀i:K,∀b:B,∀z∈C (mark i),A.mulVec z (.inl (i,b))=0) ∧
      (∀i:K,∀a:R,∀z∈C (mark i),A.mulVec z (.inr (.inl (a,i)))=0) ∧
      (∀ij:HighOff2227 K,∀z∈C (mark ij.val.1),A.mulVec z (.inr (.inr ij))=0) ∧
      (∀ij:HighOff2227 K,∀z∈C (mark ij.val.2),A.mulVec z (.inr (.inr ij))=0) ∧
      (∀d,∑s:Fin p→Fin (a*b-r),lam d s*(F.submatrix s id).det=0) ∧
      MvPolynomial.eval (Sum.elim (fun t=>A t.1 t.2) (fun t=>lam t.1 t.2)) q≠0 := by
  classical
  obtain ⟨qt,nqt,TP⟩:=paper_native_terminal_of_true_ceil_mass ht ta tb hab mass rL
  let G (u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ) (F:PaperRawFVars1716 a b r→ℂ):Prop :=
    paperRawSupportRank1716 u F=p0 ∧ (∀i,paperRawOwnerRank1716 u F i=w) ∧
      eval (u ∘ Sum.inl) qt≠0
  obtain ⟨nu,p',w',cap',pk,_,allq⟩:=paper_actual_kernel_peak_negative_49_rows0031 (t:=τ) hr hab hcr room bad
  obtain ⟨rfl,rfl,rfl⟩:=high_peaks_agree_across_genuine_layers2227 hr peak pk cap cap'
  obtain ⟨u0,F0,layer,_,_⟩:=peak.witness
  let qraw:=rename (Sum.inl : PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r (Fin (r-c))) qt
  have raw_ne:qraw≠0:=fun h=>nqt ((rename_eq_zero_iff_of_injective qt Sum.inl_injective).mp h)
  let Raw:=paperRawKernelPoly1716 a b r (Fin (r-c))
  obtain ⟨s0,ns,hmax⟩:=high_rank_guard_at_seed2135 Raw u0
  have rank0:(Raw.map (eval u0)).rank=mu:=layer.1
  have rawHit:paperKernelHit1550 Raw mu (rename Sum.inl qraw):=
    high_raw_test_hit2135 Raw mu s0 (fun h=>ns (h ▸ map_zero _))
      (fun v hv=>le_antisymm (cap v) (rank0 ▸ hmax v hv)) qraw raw_ne
  have mix:∀g:MvPolynomial (PaperRawPairVars1716 a b r (Fin (r-c))⊕PaperRawFVars1716 a b r) ℂ,
      paperKernelHit1550 Raw mu g→
      ∃u F,paperRawPairLayer1716 mu u F ∧ G u F ∧ eval (Sum.elim u F) g≠0:=by
    intro g hit
    have joint:=paper_actual_kernel_test_product1550 Raw mu cap g (rename Sum.inl qraw) hit rawHit
    obtain ⟨u,N,F,k,pass,hLayer,hP,hW,hN,hRad,f,hf,hF,n,R0,hR,h48,s,hs,dec,row⟩:=allq _ joint
    erw [map_mul,mul_ne_zero_iff] at pass
    have qtest:eval (u ∘ Sum.inl) qt≠0:=by
      have z:=pass.2
      erw [eval_rename] at z
      change eval u qraw≠0 at z
      unfold qraw at z
      erw [eval_rename] at z
      exact z
    exact ⟨u,F,hLayer,⟨hP,hW,qtest⟩,pass.1⟩
  obtain ⟨qA,qAne,split⟩:=paper_joint_cell_lambda_specialization0323 q hq
  obtain ⟨dl,yl,dr,yr,v,N0,rad0,inj0,ran0,pass⟩:=offer qA qAne
  let B0:=qrFullOwnedPoly2039 (O:=Fin (r-c)) mark dl yl dr yr
  obtain ⟨u,F,N,⟨sup,own,test⟩,layer,all,good,inj,rad,hC⟩:=
    paper_same_raw_record_full_profile_and_mixed_gains mx cap ub att G mix B0 qA v N0 rad0 inj0 ran0 pass
  let K0 (i:Fin r):=ker ((RectangularH3.SharedSpine.rawPairNormalConstraint
    (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
  let T (i:Fin r):=Nᵀ*paperRawArms2135 u i
  obtain ⟨ff,k,n,S,old,mode,phys,max,delta,sameS,dimP,sameF⟩:=
    paper_same_fibre_original_expanded_strong_count_data hab hcr bad mx cap peak ub u F N layer sup own inj rad hC all
  let A:Matrix (HighRealRows2227 K R B) (Fin (a*b-r)) ℂ:=(B0.map (eval u))*N
  have qAval:eval (fun t=>A t.1 t.2) qA≠0:=good
  obtain ⟨qL,qLne,read⟩:=split (fun t=>A t.1 t.2) qAval
  have dimS:finrank ℂ ↥(ker S.transpose.mulVecLin)=p:=by simpa only [fix] using dimP
  obtain ⟨Z,M,lam,Zdim,ran,cDim,ann,ev⟩:=qrActualFixedFibreLambda2039 K0 T old
    (paperRawGamma1716 u) ff k p0 w c p (1+r*w-c*p) mode phys max delta
    (by simp only [Fintype.card_fin];omega) ⟨⟨0,hr⟩⟩ pc S sameS dimS
    (by simpa only [Fintype.card_fin] using pe) (by simp only [Fintype.card_fin]) qL qLne
  let C (i:Fin r):=Z⊓K0 i
  have term(s:Fin τ↪Fin r):(⊤⊓⨅j,K0 (s j))=⊥:=by
    apply eq_bot_iff.mpr
    intro z hz
    have Hz:(N*ᵥz)=0:=by
      apply TP (u ∘ Sum.inl) test s
      intro i
      have mem:=(Submodule.mem_iInf _).mp hz.2 i
      change ((RectangularH3.SharedSpine.rawPairNormalConstraint
        (paperRawX1716 u) (paperRawY1716 u) (s i))*N).mulVecLin z=0 at mem
      rw [Matrix.mulVecLin_mul,LinearMap.comp_apply] at mem
      exact mem
    change z=0
    exact inj (by simpa using Hz)
  have termC(s:Fin τ↪Fin r):(⊤⊓⨅j,C (s j))=⊥:=by
    apply le_antisymm _ bot_le
    rw [←term s]
    apply inf_le_inf le_rfl
    exact iInf_mono fun j=>inf_le_right
  refine ⟨A,Z,C,M,lam,Zdim,ran,fun i=>inf_le_left,cDim,termC,?_,?_,?_,?_,ann,?_⟩
  · intro i b z hz
    change (∑e,A (.inl (i,b)) e*z e)=0
    apply qrActualRowRangeAnnihilates2039 (T (mark i))
    · exact fbActualArmRange2039 mark i u N (dl i b) (yl i b)
    · rw [←old (mark i)]
      exact hz.2
  · intro i a z hz
    change (∑e,A (.inr (.inl (a,i))) e*z e)=0
    apply qrActualRowRangeAnnihilates2039 (T (mark i))
    · exact fbActualArmRange2039 mark i u N (dr a i) (yr a i)
    · rw [←old (mark i)]
      exact hz.2
  · intro ij z hz
    change (∑e,A (.inr (.inr ij)) e*z e)=0
    apply qrActualRowRangeAnnihilates2039 (T (mark ij.val.1))
    · exact fbActualSharedRangeFirst2039 mark ij.val.1 ij.val.2 u N
    · rw [←old (mark ij.val.1)]
      exact hz.2
  · intro ij z hz
    change (∑e,A (.inr (.inr ij)) e*z e)=0
    apply qrActualRowRangeAnnihilates2039 (T (mark ij.val.2))
    · exact fbActualSharedRangeSecond2039 mark ij.val.1 ij.val.2 u N
    · rw [←old (mark ij.val.2)]
      exact hz.2
  · rw [←read]
    exact ev

#print axioms qrActualRowRangeAnnihilates2039
#print axioms qrActualNativeJointRowSupply2039
end
end RectangularH3.PaperPencil
