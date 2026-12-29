import Axes726
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxRecDepth 34000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

local instance (K : Type) [Fintype K] [DecidableEq K] : Fintype (RectangularH3.PaperPencil.HighOff2227 K) := by
  unfold RectangularH3.PaperPencil.HighOff2227
  infer_instance
local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (RectangularH3.PaperPencil.HighRealRows2227 K R B) := by
  unfold RectangularH3.PaperPencil.HighRealRows2227 RectangularH3.PaperPencil.HighOff2227
  infer_instance
local instance (K R B : Type) [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] : Fintype (RectangularH3.PaperPencil.HighRealRows2227 K R B) := by
  unfold RectangularH3.PaperPencil.HighRealRows2227 RectangularH3.PaperPencil.HighOff2227
  infer_instance

-- Sharp699
theorem paper724_the_true_full_strength_49_at_two_h_without_any_extra_arm_budget1729_both
    {a b c r τ h mu p w:ℕ}
    (_ha:0<a)(_hb:0<b)(_ar:a≤r)(br:b≤r)(hr:0<r)(hab:r≤a*b)(cr:c≤r)
    (ht:0<τ)(ta:τ≤a)(tb:τ≤b)(th:τ≤h+1)(hR:h+1≤r)
    (width:a+b-2≤a*b-r)(mass:a*b-r≤τ*(a+b-2-τ+1))
    (rL:τ+2≤a+b)(room:a*b-r+(τ+1)≤r)(bad:¬GridSpan a b c r)
    (hμ:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p w)
    (top:r=expected a b c)(a7:7≤a)(ab:7≤b)(edge:a+b-2+5≤c)(hw:2*h≤w):
    ∀q:MvPolynomial (PaperRawPairVars1716 a b r (Fin (r-c))⊕PaperRawFVars1716 a b r) ℂ,
      paperKernelHit1550 (paperRawKernelPoly1716 a b r (Fin (r-c))) mu q →
      ∃ (u : PaperRawPairVars1716 a b r (Fin (r-c))→ℂ) (N : Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)
        (F : PaperRawFVars1716 a b r→ℂ) (k : ℕ),eval (Sum.elim u F) q≠0 ∧
        paperRawPairLayer1716 mu u F ∧ paperRawSupportRank1716 u F=p ∧ (∀i,paperRawOwnerRank1716 u F i=w) ∧
        Function.Injective N.mulVec ∧ range N.mulVecLin=ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin ∧
        let K (i : Fin r):=ker ((rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
        let T (i : Fin r):=Nᵀ*paperRawArms2135 u i
        ∃ f : ∀i,K i,paperPhysicalLayer2135 K T k p (fun _=>w) (paperRawGamma1716 u) f ∧
          N*paperLabelMatrix2135 K f=paperLiteralSupport1550 F ∧
          ∃(n : ℕ) (R0 : Matrix (Fin (a*b-r)) (Fin n) ℂ),
            range R0.mulVecLin=paperPhysicalS2135 T (paperLabelMatrix2135 K f) ∧
            let Z:=ker R0ᵀ.mulVecLin
            let Φ:=finrank ℂ (paperOwnerEvalSpan2135 R0 T);let z:=finrank ℂ ((Fin (a*b-r)→ℂ)⧸Z)
            (1+r*w-c*finrank ℂ Z)+Φ≤finrank ℂ Z*z ∧
            (1+r*w-c*finrank ℂ Z)+(finrank ℂ Z-w)*(a+b-2-w)≤w*z :=by
  classical
  obtain ⟨nu,p',w',cap',pk,_,allq⟩:=paper_actual_kernel_peak_negative_49_rows0031 (t:=τ) hr hab cr room bad
  obtain ⟨rfl,rfl,rfl⟩:=high_peaks_agree_across_genuine_layers2227 hr peak pk hμ cap'
  obtain ⟨u0,F0,layer,_,_⟩:=peak.witness
  obtain ⟨qh,kh,HP⟩:=paper724_all_original_live_Hj_at_every_record_on_the_genuine_two_h_peak1728_both
    top a7 ab edge br hR hab width hw hμ ⟨u0,layer.1⟩
  obtain ⟨qt,nqt,TP⟩:=paper_native_terminal_of_true_ceil_mass ht ta tb hab mass rL
  intro q hq
  let qraw:=rename (Sum.inl : PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r (Fin (r-c))) qt
  have raw_ne : qraw≠0:=fun h=>nqt ((rename_eq_zero_iff_of_injective qt Sum.inl_injective).mp h)
  let A:=paperRawKernelPoly1716 a b r (Fin (r-c))
  obtain ⟨s0,ns,hmax⟩:=high_rank_guard_at_seed2135 A u0
  have rank0 : (A.map (eval u0)).rank=mu:=layer.1
  have rawHit : paperKernelHit1550 A mu (rename Sum.inl qraw):=
    high_raw_test_hit2135 A mu s0 (fun h=>ns (h ▸ map_zero _)) (fun v hv=>le_antisymm (hμ v) (rank0 ▸ hmax v hv)) qraw raw_ne
  have first:=paper_actual_kernel_test_product1550 A mu hμ q qh hq kh
  have joint:=paper_actual_kernel_test_product1550 A mu hμ (q*qh) (rename Sum.inl qraw) first rawHit
  obtain ⟨u,N,F,k,hnz,hLayer,hP,hW,hN,hRad,f,hf,hF,n,R0,hR,h48,s,hs,dec,row⟩:=allq _ joint
  erw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at hnz
  have hQ:eval (u ∘ Sum.inl) qt≠0:=by
    have z:=hnz.2
    erw [eval_rename] at z
    change eval u qraw≠0 at z
    unfold qraw at z
    erw [eval_rename] at z
    exact z
  let K (i : Fin r):=ker ((rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
  let T (i:Fin r):=Nᵀ*paperRawArms2135 u i
  let Z:=ker R0ᵀ.mulVecLin
  let C (i:Fin r):=(ker (T i)ᵀ.mulVecLin).comap Z.subtype
  have hpair (i:Fin r) : (T i)ᵀ=(rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N:=by
    simp only [T,paperRawArms2135,Matrix.transpose_mul,Matrix.transpose_transpose]
  let M:=paperLabelMatrix2135 K f
  let S:=range R0.mulVecLin
  let v(j:ℕ):=finrank ℂ (paperFlagSpace0031 C s j)
  have terminal:paperFlagSpace0031 C s τ=⊥:=by
    apply eq_bot_iff.mpr;intro z hz
    have H:(N*ᵥz.val)=0:=by
      apply TP (u ∘ Sum.inl) hQ (paperFlagPrefix0031 s hs (by omega:τ≤τ+1))
      intro i
      have mem:=(Submodule.mem_iInf _).mp hz.2 i
      change (T (s i.val))ᵀ.mulVecLin z.val=0 at mem
      rw [hpair,Matrix.mulVecLin_mul,LinearMap.comp_apply] at mem
      exact mem
    change z=0;exact Subtype.ext (hN (by simpa using H))
  have hw':∀i,(Mᵀ*T i).rank=w:=hf.2.2.2
  have HJ:=HP u F hnz.1.2 hLayer hW N M hN hRad hF hw'
  have eqv(j:ℕ):v j=finrank ℂ (Z⊓⨅i:Fin j,ker (T (s i.val))ᵀ.mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ)):=by
    have eq:paperFlagSpace0031 C s j=⨅i:Fin j,C (s i.val):=top_inf_eq _
    exact (congrArg (fun W:Submodule ℂ Z=>finrank ℂ W) eq).trans
      (paper_actual_intersection_dimension_p60 Z (fun i:Fin j=>ker (T (s i.val))ᵀ.mulVecLin))
  have actual(j:ℕ)(pos:0<j)(jt:j<τ)(nz:0<v j):
      j*(a+b-2-w)≤finrank ℂ (⨆i:Fin j,S⊓range (T (s i.val)).mulVecLin :Submodule ℂ (Fin (a*b-r)→ℂ)):=by
    cases j with
    | zero=>omega
    | succ t=>
      have sm:t<min a (min b r):=by simp only [lt_min_iff];omega
      let emb:=paperFlagPrefix0031 s hs (by omega:t+1≤τ+1)
      have hPos:0<finrank ℂ (Z⊓⨅i:Fin (t+1),ker (T (emb i))ᵀ.mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ)):=eqv _ ▸ nz
      change _≤finrank ℂ (⨆i:Fin (t+1),range R0.mulVecLin⊓range (T (emb i)).mulVecLin :Submodule ℂ (Fin (a*b-r)→ℂ))
      rw [hR]
      exact HJ ⟨t,sm⟩ (by change t+1≤h+1;omega) emb Z hPos
  have h0:v τ=0:=by dsimp only [v];rw [terminal,finrank_bot]
  have sharp:=paper_original_sharp49_from_true_direct_H R0 T M (a+b-2) w (1+r*w-c*finrank ℂ Z) τ s hR hw'
    h0 actual dec row h48
  exact ⟨u,N,F,k,hnz.1.1,hLayer,hP,hW,hN,hRad,f,hf,hF,n,R0,hR,h48,sharp⟩

-- Sharp699
theorem paper724_same_native_expanded_profile_supplies_strong50_from_only_two_h_weight1722_both
    {h a b c r mu p0 w P:ℕ} {K B R:Type} [Fintype K] [Fintype B] [Fintype R]
    [DecidableEq K] [DecidableEq B] [DecidableEq R]
    (hab:r≤a*b) (hcr:c≤r) (hr:0<r) (bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ) (p0c:p0≤c) (pE:P≤a*b-r) (pi:P=a*b-r+r*w+r-mx 0)
    (mark:K↪Fin r) (peer:K→Fin h↪K) (other:∀i j,peer i j≠i)
    (idx:K→(B⊕R)⊕(Fin h⊕Fin h)↪HighRealRows2227 K R B)
    (hi:∀i b,idx i (.inl (.inl b))=.inl (i,b))
    (hj:∀i r,idx i (.inl (.inr r))=.inr (.inl (r,i)))
    (hl:∀i j,idx i (.inr (.inl j))=.inr (.inr ⟨(peer i j,i),other i j⟩))
    (ht:∀i j,idx i (.inr (.inr j))=.inr (.inr ⟨(i,peer i j),Ne.symm (other i j)⟩))
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (atTop:r=expected a b c)(ha:7≤a)(hab2:7≤b)(edge:a+b-2+5≤c)(br:b≤r)(paid:2*h≤w)
    (offer:∀q:MvPolynomial (HighRealRows2227 K R B×Fin (a*b-r)) ℂ,q≠0→
      ∃(dy:K→B→Fin b→ℂ)(dx:R→Fin a→ℂ)(v:HighS2135 a b r (Fin (r-c))→ℂ)(N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
      (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧ Function.Injective N.mulVec ∧
      range N.mulVecLin=ker (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
      eval (fun t=>((high_real_alias_poly2227 mark dy dx).map (eval v)*N) t.1 t.2) q≠0)
    (m n qcount:ℕ) (lc:Fintype.card ((B⊕R)⊕(Fin h⊕Fin h))=m+w)
    (rc:Fintype.card (HighRealRows2227 K R B)=Fintype.card K*m+n)
    (marg:Fintype.card (Fin P→Fin (a*b-r))=1+qcount):
    (1+r*w-c*P)+Fintype.card K*m*P≤P*(a*b-r-P)+Fintype.card K*w*m:=by
  classical
  let Alt(u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ)(F:PaperRawFVars1716 a b r→ℂ):Prop:=
    (∃flip:Bool,∀i:K,let W:=Submodule.span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip (mark i) t u F))
      LinearIndependent ℂ (W.mkQ ∘ (fun j:Fin h=>paper724WholeSourceArm1635 (!flip) (mark i) (mark (peer i j)) u F))) ∨
    ∀i:K,2*h≤((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(mark (peer i j),mark i))
      (fun j:Fin h=>(mark i,mark (peer i j))))).map (eval (Sum.elim u F))).rank
  let G(u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ)(F:PaperRawFVars1716 a b r→ℂ):Prop:=
    paperRawSupportRank1716 u F=p0 ∧ (∀i,paperRawOwnerRank1716 u F i=w) ∧ Alt u F
  have mix:∀g:MvPolynomial (PaperRawPairVars1716 a b r (Fin (r-c))⊕PaperRawFVars1716 a b r) ℂ,
      paperKernelHit1550 (paperRawKernelPoly1716 a b r (Fin (r-c))) mu g→
      ∃u F,paperRawPairLayer1716 mu u F ∧ G u F ∧ eval (Sum.elim u F) g≠0:=by
    subst r
    intro g hit
    obtain ⟨u,F,layer,pass,sp,own,low|high⟩:=
      paper724_original_low_arms_all_gain_or_each_has_a_real_two_h_mixed_source1719_both ha hab2 edge br paid cap peak g hit
    · obtain ⟨flip,low⟩:=low
      refine ⟨u,F,layer,⟨sp,own,Or.inl ⟨flip,?_⟩⟩,pass⟩
      intro i
      let e:Fin h↪Fin (expected a b c):=(peer i).trans mark
      have ne:∀j,e j≠mark i:=fun j eq=>other i j (mark.injective eq)
      exact ((low (mark i)).2 h le_rfl e ne).1
    · let o:Fin (expected a b c):=⟨0,hr⟩
      obtain ⟨e,ne,rank⟩:=high o
      obtain ⟨v,N,ly,⟨sp',ow',pair⟩,good⟩:=
        paper724_one_paired_minor_source_supplies_every_q_of_the_actual_marked_roster1703 hr peak cap
          u F layer o e ne rank mark peer other g hit
      exact ⟨v,N,ly,⟨sp',ow',Or.inr pair⟩,good⟩
  have h:=paper_native_strong50_only_original_row_annihilation (E:=Fin (a*b-r)) (I:=K) (R:=HighRealRows2227 K R B) (RR:=Fin r) (L:=(B⊕R)⊕(Fin h⊕Fin h))
    (D:=Fin (1+r*w-c*P)) (H:=Fin P) (Z:=Fin (a*b-r-P)) (Q:=Fin qcount)
    (M:=Fin m) (N:=Fin n) (W:=Fin w) (O:=Fin (r-c)) (TRow:=Fin r⊕(Fin a⊕Fin b))
    c p0 w mark idx ⟨⟨0,hr⟩⟩ (by simp only [Fintype.card_fin];omega) p0c (Fintype.card_fin _)
    (by simpa only [Fintype.card_fin] using lc) (by simpa only [Fintype.card_fin] using rc)
    (by simp only [Fintype.card_fin];omega) (by simpa only [Fintype.card_fin] using marg) (by
      intro q hq
      obtain ⟨dy,dx,v,N0,rad0,inj0,ran0,pass⟩:=offer q hq
      let B0:=high_real_alias_poly2227 (O:=Fin (r-c)) mark dy dx
      obtain ⟨u,F,N,⟨sup,own,altern⟩,layer,all,good,inj,rad,hC⟩:=
        paper_same_raw_record_full_profile_and_mixed_gains mx cap ub att G mix B0 q v N0 rad0 inj0 ran0 pass
      let K0(i:Fin r):=ker ((rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
      let T(i:Fin r):=Nᵀ*paperRawArms2135 u i
      obtain ⟨ff,k,dim,S,old,mode,phys,max,delta,sameS,dimP,sameF⟩:=
        paper_same_fibre_original_expanded_strong_count_data hab hcr bad mx cap peak ub u F N layer sup own inj rad hC all
      have coupled:(∀i,range (Matrix.of (fun (d:Fin (a*b-r))(l:(B⊕R)⊕(Fin h⊕Fin h))=>(B0.map (eval u)*N) (idx i l) d)).mulVecLin≤
          range (Nᵀ*paperRawArms2135 u (mark i)).mulVecLin) ∧
          Function.Injective ((highJointBlockPoly2227 idx (B0.map (eval u)*N)).map
            (eval (fun t=>(paperLabelMatrix2135 K0 ff) t.1 t.2))).mulVec:=by
        rcases altern with ⟨flip,low⟩|high
        · exact paper724_either_genuine_low_arm_gives_the_same_native_aliased_joint1721
            mark peer other idx hi hj hl ht dy dx u F N (paperLabelMatrix2135 K0 ff) sameF flip low
        · exact paper724_original_two_sided_pairs_really_give_same_physical_joint1617
            mark peer other idx hi hj hl ht dy dx u F N (paperLabelMatrix2135 K0 ff) sameF high
      obtain ⟨inc,joint⟩:=coupled
      exact ⟨B0.map (eval u)*N,K0,T,paperRawGamma1716 u,ff,k,dim,S,good,old,mode,phys,max,delta,sameS,
        by simpa only [Fintype.card_fin,pi] using dimP,by simp only [Fintype.card_fin];omega,inc,joint⟩)
  simpa only [Fintype.card_fin] using h

-- Sharp699
theorem paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730_both
    {a b c r τ h mu p0 w p:ℕ} (hr:0<r)(ab:r≤a*b)(cr:c≤r)
    (ar:a≤r)(br:b≤r)(ht:0<τ)(ta:τ≤a)(tb:τ≤b)(th:τ≤h+1)(hR:h+1≤r)
    (ka:h+1≤a)(kb:h+1≤b)(width:a+b-2≤a*b-r)(mass:a*b-r≤τ*(a+b-2-τ+1))
    (rL:τ+2≤a+b)(room:a*b-r+(τ+1)≤r)(bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ)(pc:p0≤c)(wp:w≤p)(pe:p≤a*b-r)(fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (Er:a*b-r≤r)(budget:c*(a*b-r)≤r*(a+b-2))(E0:0<a*b-r)(top:r=expected a b c)(a7:7≤a)(abOrd:7≤b)(edge:a+b-2+5≤c)(big:2*h≤w)
    (mark:Fin (h+1)↪Fin r)
    (offer:∀q:MvPolynomial (HighRealRows2227 (Fin (h+1)) (Fin (a-(h+1))) (Fin (b-(h+1)))×Fin (a*b-r)) ℂ,q≠0→
      ∃(dy:Fin (h+1)→Fin (b-(h+1))→Fin b→ℂ)(dx:Fin (a-(h+1))→Fin a→ℂ)(v:HighS2135 a b r (Fin (r-c))→ℂ)
        (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
      (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧ Function.Injective N.mulVec ∧
      range N.mulVecLin=ker (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
      eval (fun t=>((high_real_alias_poly2227 mark dy dx).map (eval v)*N) t.1 t.2) q≠0):
    let E:=a*b-r;let L:=a+b-2;let D:=1+r*w-c*p
    w<L ∧ D+(p-w)*(L-w)≤w*(E-p) ∧ D+(h+1)*(L-w)*(p-w)≤p*(E-p):=by
  classical
  intro E L D
  let k:=h+1
  have kh:k=h+1:=rfl
  have la:L+2=a+b:=by dsimp [L];omega
  have all:= paper724_the_true_full_strength_49_at_two_h_without_any_extra_arm_budget1729_both
    (τ:=τ) (h:=h) (by omega:0<a) (by omega:0<b) ar br hr ab cr ht ta tb th hR width mass rL room bad cap peak top a7 abOrd edge big
  let empty:Fin 0↪Fin r:=⟨Fin.elim0,fun v=>Fin.elim0 v⟩
  obtain ⟨ua,Fa,la',ea⟩:=att
  obtain ⟨dq,dqH,read⟩:=paper_empty_subset_kernel_guard_for_enlarged_dimension (m:=mx 0)
    (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) (mu:=mu) (fun u F hy=>ub u F hy 0 empty)
    ⟨ua,Fa,la',ea 0 empty⟩
  obtain ⟨u,N,F,_,nz,raw,_,oh,inj,rad,_,_,same,_,R0,trueS,_,s49⟩:=all dq dqH
  let Z:=ker R0ᵀ.mulVecLin
  have ez:finrank ℂ Z=p:=by
    have v:=paper_enlarged_dimension_from_raw_empty_at_any_point ab u F N _ R0 w inj rad same oh trueS
    rw [read u F raw nz] at v;exact v.trans fix.symm
  have es:finrank ℂ ((Fin E→ℂ)⧸Z)=E-p:=by
    have d:=Z.finrank_quotient_add_finrank
    rw [ez,Module.finrank_pi,Fintype.card_fin] at d;exact Nat.eq_sub_of_add_eq d
  change (1+r*w-c*finrank ℂ Z)+(finrank ℂ Z-w)*(L-w)≤w*finrank ℂ ((Fin E→ℂ)⧸Z) at s49
  rw [ez,es] at s49
  dsimp only [E] at s49
  have wL:w<L:=paper_real_weight_strict_cap_p60 Er budget (Nat.add_sub_of_le pe) (by omega)
  let B:=Fin (b-k);let R:=Fin (a-k)
  let peer:Fin k→Fin h↪Fin k:=fun i=>i.succAboveEmb
  have ho(i:Fin k)(j:Fin h):peer i j≠i:=Fin.succAbove_ne _ _
  obtain ⟨idx,_,_,iy,ix,il,it,_⟩:=high_exactly_shared_roster2227 (B:=B) (R:=R) peer ho
  let rem:=L-w
  let rows:=Fintype.card (HighRealRows2227 (Fin k) R B)
  have rowCard:rows=k*(L-h):=by
    unfold rows HighRealRows2227
    erw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,high_offdiag_card2227]
    simp only [Fintype.card_fin,R,B]
    rw [show L-h=(b-k)+(a-k)+(k-1) by omega]
    ring
  have count:k*rem≤rows:=rowCard ▸ Nat.mul_le_mul_left k (by dsimp only [rem];omega)
  have left:Fintype.card ((B⊕R)⊕(Fin h⊕Fin h))=rem+w:=by
    simp only [Fintype.card_sum,Fintype.card_fin,B,R,rem];omega
  let cc:=Fintype.card (Fin p→Fin E)
  have cc0:0<cc:=Fintype.card_pos_iff.mpr ⟨fun _=>⟨0,E0⟩⟩
  have strong:=paper724_same_native_expanded_profile_supplies_strong50_from_only_two_h_weight1722_both
    ab cr hr bad mx pc pe fix mark peer ho idx iy ix il it cap peak ub ⟨ua,Fa,la',ea⟩ top a7 abOrd edge br big offer rem (rows-k*rem) (cc-1)
    left (by rw [Fintype.card_fin];change rows=k*rem+(rows-k*rem);omega) (by change cc=1+(cc-1);omega)
  simp only [Fintype.card_fin] at strong
  have ee:k*rem*p=k*rem*(p-w)+k*rem*w:=by rw [←Nat.mul_add,Nat.sub_add_cancel wp]
  have ee':k*w*rem=k*rem*w:=by ring
  rw [ee,ee'] at strong
  have s50:D+k*(L-w)*(p-w)≤p*(E-p):=by change 1+r*w-c*p+k*rem*(p-w)≤p*(a*b-r-p);omega
  exact ⟨wL,s49,s50⟩

-- Cycle703
theorem restricted703_both
    {h a b c r mu p0 w P:ℕ} {K B R X:Type} [Fintype X] [DecidableEq X] [Fintype K] [Fintype B] [Fintype R]
    [DecidableEq K] [DecidableEq B] [DecidableEq R]
    (hab:r≤a*b) (hcr:c≤r) (hr:0<r) (bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ) (p0c:p0≤c) (pE:P≤a*b-r) (pi:P=a*b-r+r*w+r-mx 0)
    (mark:K↪Fin r)
    (peall : K→(Fin h⊕X)↪K) (ne:∀i j,peall i j≠i)
    (sep:∀i t s,peall (peall i (.inr t)) (.inl s)≠i)
    (allRows:K→(B⊕R)⊕((Fin h⊕X)⊕(Fin h⊕X))↪HighRealRows2227 K R B)
    (yy:∀i b,allRows i (.inl (.inl b))=.inl (i,b))
    (xx:∀i r,allRows i (.inl (.inr r))=.inr (.inl (r,i)))
    (ll:∀i j,allRows i (.inr (.inl j))=.inr (.inr ⟨(peall i j,i),ne i j⟩))
    (tt:∀i j,allRows i (.inr (.inr j))=.inr (.inr ⟨(i,peall i j),Ne.symm (ne i j)⟩))
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (atTop:r=expected a b c)(ha:7≤a)(hab2:7≤b)(edge:a+b-2+5≤c)(br:b≤r)(paid:2*h≤w)
    (offer:∀q:MvPolynomial (HighRealRows2227 K R B×Fin (a*b-r)) ℂ,q≠0→
      ∃(dy:K→B→Fin b→ℂ)(dx:R→Fin a→ℂ)(v:HighS2135 a b r (Fin (r-c))→ℂ)(N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
      (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧ Function.Injective N.mulVec ∧
      range N.mulVecLin=ker (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
      eval (fun t=>((high_real_alias_poly2227 mark dy dx).map (eval v)*N) t.1 t.2) q≠0)
    (m n qcount:ℕ) (lc:Fintype.card (((B⊕R)⊕(Fin h⊕Fin h))⊕X)=m+w)
    (rc:Fintype.card (HighRealRows2227 K R B)=Fintype.card K*m+n)
    (marg:Fintype.card (Fin P→Fin (a*b-r))=1+qcount):
    (1+r*w-c*P)+Fintype.card K*m*P≤P*(a*b-r-P)+Fintype.card K*w*m:=by
  classical
  let core:=(B⊕R)⊕(Fin h⊕Fin h)
  let ext (i:K) : core⊕X ↪ HighRealRows2227 K R B := Bank29.ext30.trans (allRows i)
  let idx (i:K) : (B⊕R)⊕(Fin h⊕Fin h) ↪ HighRealRows2227 K R B := Function.Embedding.inl.trans (ext i)
  let peer (i:K) : Fin h ↪ K := Function.Embedding.inl.trans (peall i)
  have other (i:K) (t : Fin h) : peer i t≠i := ne i (.inl t)
  have hi : ∀i b,idx i (.inl (.inl b))=.inl (i,b) := yy
  have hj : ∀i r,idx i (.inl (.inr r))=.inr (.inl (r,i)) := xx
  have hl : ∀i j,idx i (.inr (.inl j))=.inr (.inr ⟨(peer i j,i),other i j⟩) := fun i j=>ll i (.inl j)
  have ht : ∀i j,idx i (.inr (.inr j))=.inr (.inr ⟨(i,peer i j),Ne.symm (other i j)⟩) := fun i j=>tt i (.inl j)
  have pr:=Bank29.roster30 peall ne sep allRows yy xx ll tt
  let Alt(u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ)(F:PaperRawFVars1716 a b r→ℂ):Prop:=
    (∃flip:Bool,∀i:K,let W:=Submodule.span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip (mark i) t u F))
      LinearIndependent ℂ (W.mkQ ∘ (fun j:Fin h=>paper724WholeSourceArm1635 (!flip) (mark i) (mark (peer i j)) u F))) ∨
    ∀i:K,2*h≤((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(mark (peer i j),mark i))
      (fun j:Fin h=>(mark i,mark (peer i j))))).map (eval (Sum.elim u F))).rank
  let G(u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ)(F:PaperRawFVars1716 a b r→ℂ):Prop:=
    paperRawSupportRank1716 u F=p0 ∧ (∀i,paperRawOwnerRank1716 u F i=w) ∧ Alt u F
  have mix:∀g:MvPolynomial (PaperRawPairVars1716 a b r (Fin (r-c))⊕PaperRawFVars1716 a b r) ℂ,
      paperKernelHit1550 (paperRawKernelPoly1716 a b r (Fin (r-c))) mu g→
      ∃u F,paperRawPairLayer1716 mu u F ∧ G u F ∧ eval (Sum.elim u F) g≠0:=by
    subst r
    intro g hit
    obtain ⟨u,F,layer,pass,sp,own,low|high⟩:=
      paper724_original_low_arms_all_gain_or_each_has_a_real_two_h_mixed_source1719_both ha hab2 edge br paid cap peak g hit
    · obtain ⟨flip,low⟩:=low
      refine ⟨u,F,layer,⟨sp,own,Or.inl ⟨flip,?_⟩⟩,pass⟩
      intro i
      let e:Fin h↪Fin (expected a b c):=(peer i).trans mark
      have ne:∀j,e j≠mark i:=fun j eq=>other i j (mark.injective eq)
      exact ((low (mark i)).2 h le_rfl e ne).1
    · let o:Fin (expected a b c):=⟨0,hr⟩
      obtain ⟨e,ne,rank⟩:=high o
      obtain ⟨v,N,ly,⟨sp',ow',pair⟩,good⟩:=
        paper724_one_paired_minor_source_supplies_every_q_of_the_actual_marked_roster1703 hr peak cap
          u F layer o e ne rank mark peer other g hit
      exact ⟨v,N,ly,⟨sp',ow',Or.inr pair⟩,good⟩
  have h:=paper_native_strong50_only_original_row_annihilation (E:=Fin (a*b-r)) (I:=K) (R:=HighRealRows2227 K R B) (RR:=Fin r) (L:=((B⊕R)⊕(Fin h⊕Fin h))⊕X)
    (D:=Fin (1+r*w-c*P)) (H:=Fin P) (Z:=Fin (a*b-r-P)) (Q:=Fin qcount)
    (M:=Fin m) (N:=Fin n) (W:=Fin w) (O:=Fin (r-c)) (TRow:=Fin r⊕(Fin a⊕Fin b))
    c p0 w mark ext ⟨⟨0,hr⟩⟩ (by simp only [Fintype.card_fin];omega) p0c (Fintype.card_fin _)
    (by simpa only [Fintype.card_fin] using lc) (by simpa only [Fintype.card_fin] using rc)
    (by simp only [Fintype.card_fin];omega) (by simpa only [Fintype.card_fin] using marg) (by
      intro q hq
      obtain ⟨dy,dx,v,N0,rad0,inj0,ran0,pass⟩:=offer q hq
      let B0:=high_real_alias_poly2227 (O:=Fin (r-c)) mark dy dx
      obtain ⟨u,F,N,⟨sup,own,altern⟩,layer,all,good,inj,rad,hC⟩:=
        paper_same_raw_record_full_profile_and_mixed_gains mx cap ub att G mix B0 q v N0 rad0 inj0 ran0 pass
      let K0(i:Fin r):=ker ((rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
      let T(i:Fin r):=Nᵀ*paperRawArms2135 u i
      obtain ⟨ff,k,dim,S,old,mode,phys,max,delta,sameS,dimP,sameF⟩:=
        paper_same_fibre_original_expanded_strong_count_data hab hcr bad mx cap peak ub u F N layer sup own inj rad hC all
      have coupled:(∀i,range (Matrix.of (fun (d:Fin (a*b-r))(l:(B⊕R)⊕(Fin h⊕Fin h))=>(B0.map (eval u)*N) (idx i l) d)).mulVecLin≤
          range (Nᵀ*paperRawArms2135 u (mark i)).mulVecLin) ∧
          Function.Injective ((highJointBlockPoly2227 idx (B0.map (eval u)*N)).map
            (eval (fun t=>(paperLabelMatrix2135 K0 ff) t.1 t.2))).mulVec:=by
        rcases altern with ⟨flip,low⟩|high
        · exact paper724_either_genuine_low_arm_gives_the_same_native_aliased_joint1721
            mark peer other idx hi hj hl ht dy dx u F N (paperLabelMatrix2135 K0 ff) sameF flip low
        · exact paper724_original_two_sided_pairs_really_give_same_physical_joint1617
            mark peer other idx hi hj hl ht dy dx u F N (paperLabelMatrix2135 K0 ff) sameF high
      have rawInc:=paper_literal_four_aliases_in_original_owner_images mark peall ne allRows yy xx ll tt dy dx u N
      have inc (i:K) : range (Matrix.of (fun (d:Fin (a*b-r))(l:core⊕X)=>(B0.map (eval u)*N) (ext i l) d)).mulVecLin≤
          range (Nᵀ*paperRawArms2135 u (mark i)).mulVecLin:=by
        refine le_trans ?_ (rawInc i)
        rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
        apply Submodule.span_mono
        rintro _ ⟨s,rfl⟩
        exact ⟨Bank29.ext30 s,rfl⟩
      have joint:=Bank29.privateExtension30 idx ext (fun _ _=>rfl) pr (B0.map (eval u)*N)
         (paperLabelMatrix2135 K0 ff) coupled.2
      exact ⟨B0.map (eval u)*N,K0,T,paperRawGamma1716 u,ff,k,dim,S,good,old,mode,phys,max,delta,sameS,
        by simpa only [Fintype.card_fin,pi] using dimP,by simp only [Fintype.card_fin];omega,inc,joint⟩)
  simpa only [Fintype.card_fin] using h

-- Alias704
theorem cycle704_both
    {a b c r h mu p0 w p:ℕ} (hr:0<r)(ab:r≤a*b)(cr:c≤r)
    (br:b≤r)(ka:h+1≤a)(kb:h+1≤b)(bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ)(pc:p0≤c)(wp:w≤p)(pe:p≤a*b-r)(fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (E0:0<a*b-r)(top:r=expected a b c)(a7:7≤a)(abOrd:7≤b)(edge:a+b-2+5≤c)(small:w<2*h)(len:2*(h+1)-3+h≤a+b-2)
    (mark:Fin (h+1)↪Fin r)
    (offer:∀q:MvPolynomial (HighRealRows2227 (Fin (h+1)) (Fin (a-(h+1))) (Fin (b-(h+1)))×Fin (a*b-r)) ℂ,q≠0→
      ∃(dy:Fin (h+1)→Fin (b-(h+1))→Fin b→ℂ)(dx:Fin (a-(h+1))→Fin a→ℂ)(v:HighS2135 a b r (Fin (r-c))→ℂ)
        (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
      (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧ Function.Injective N.mulVec ∧
      range N.mulVecLin=ker (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
      eval (fun t=>((high_real_alias_poly2227 mark dy dx).map (eval v)*N) t.1 t.2) q≠0):
    let E:=a*b-r;let L:=a+b-2;let D:=1+r*w-c*p
    D+(h+1)*(L-w-(h-Bank29.count30 h (w/2)))*(p-w)≤p*(E-p):=by
  classical
  intro E L D
  let k:=h+1
  have kh:k=h+1:=rfl
  have la:L+2=a+b:=by dsimp [L];omega
  let t:=Bank29.count30 h (w/2)
  have tw : 2*t≤w := by
    dsimp only [t,Bank29.count30]
    omega
  have th : t≤h:=by omega
  let B:=Fin (b-k);let R:=Fin (a-k)
  let X:=Fin (h-t)
  have gr : Bank29.Good30 h t := Bank29.graphAll48 (by omega : w/2≤h)
  let peer:Fin k→(Fin t⊕X)↪Fin k:=fun i=>⟨Bank29.step30 h t i,fun x y=>(gr.1 i x).2 y⟩
  have ho(i:Fin k)(j:Fin t⊕X):peer i j≠i:=(gr.1 i j).1
  obtain ⟨idx,_,_,iy,ix,il,it,_⟩:=high_exactly_shared_roster2227 (B:=B) (R:=R) peer ho
  let rem:=L-w-(h-t)
  let rows:=Fintype.card (HighRealRows2227 (Fin k) R B)
  have rowCard:rows=k*(L-h):=by
    unfold rows HighRealRows2227
    erw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,high_offdiag_card2227]
    simp only [Fintype.card_fin,R,B]
    rw [show L-h=(b-k)+(a-k)+(k-1) by omega]
    ring
  have count:k*rem≤rows:=by
    rw [rowCard]
    exact Nat.mul_le_mul_left k (by dsimp only [rem];omega)
  have left:Fintype.card (((B⊕R)⊕(Fin t⊕Fin t))⊕X)=rem+w:=by
    simp only [Fintype.card_sum,Fintype.card_fin,B,R,X,rem];omega
  let cc:=Fintype.card (Fin p→Fin E)
  have cc0:0<cc:=Fintype.card_pos_iff.mpr ⟨fun _=>⟨0,E0⟩⟩
  have strong:=restricted703_both
    ab cr hr bad mx pc pe fix mark peer ho gr.2 idx iy ix il it cap peak ub att top a7 abOrd edge br tw offer rem (rows-k*rem) (cc-1)
    left (by rw [Fintype.card_fin];change rows=k*rem+(rows-k*rem);omega) (by change cc=1+(cc-1);omega)
  simp only [Fintype.card_fin] at strong
  have ee:k*rem*p=k*rem*(p-w)+k*rem*w:=by rw [←Nat.mul_add,Nat.sub_add_cancel wp]
  have ee':k*w*rem=k*rem*w:=by ring
  rw [ee,ee'] at strong
  change 1+r*w-c*p+k*rem*(p-w)≤p*(a*b-r-p)
  omega

#print axioms cycle704_both
end
end RectangularH3.PaperPencil
