import FBFlexibleJointSelectedV6_2039

/- Source-only mechanical transport of pinned original 1722/restricted703/
   cycle704. Exact original Alt, Good, common test and same profile remain
   verbatim, as do true-fibre count, graph extension and all arithmetic.
   Only the physical all-q row family and actual owner/joint consumers
   change; no original guard, h, m, p, w or graph direction is relaxed.
   SHA-checked generator records exact original source custody. -/
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module MvPolynomial
noncomputable section
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := instFintypeMarkPairArm_sharp699 a b r
noncomputable local instance (K : Type) [Fintype K] [DecidableEq K] : Fintype (HighOff2227 K) := instFintypeHighOff2227OfDecidableEq_cycle703 K
noncomputable local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (HighRealRows2227 K R B) := instDecidableEqHighRealRows2227_cycle703 K R B
noncomputable local instance (K R B : Type) [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] : Fintype (HighRealRows2227 K R B) := instFintypeHighRealRows2227OfDecidableEq_cycle703 K R B

theorem fbFlexibleSamePeakStrong502039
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
    (atTop:r=expected a b c)(ha:7≤a)(hab2:a≤b)(edge:a+b-2+5≤c)(br:b≤r)(paid:2*h≤w)
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark)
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
      paper724_original_low_arms_all_gain_or_each_has_a_real_two_h_mixed_source1719 ha hab2 edge br paid cap peak g hit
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
      obtain ⟨dl,yl,dr,yr,v,N0,rad0,inj0,ran0,pass⟩:=offer q hq
      let B0:=qrFullOwnedPoly2039 (O:=Fin (r-c)) mark dl yl dr yr
      obtain ⟨u,F,N,⟨sup,own,altern⟩,layer,all,good,inj,rad,hC⟩:=
        paper_same_raw_record_full_profile_and_mixed_gains mx cap ub att G mix B0 q v N0 rad0 inj0 ran0 pass
      let K0(i:Fin r):=ker ((RectangularH3.SharedSpine.rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
      let T(i:Fin r):=Nᵀ*paperRawArms2135 u i
      obtain ⟨ff,k,dim,S,old,mode,phys,max,delta,sameS,dimP,sameF⟩:=
        paper_same_fibre_original_expanded_strong_count_data hab hcr bad mx cap peak ub u F N layer sup own inj rad hC all
      have coupled:(∀i,range (Matrix.of (fun (d:Fin (a*b-r))(l:(B⊕R)⊕(Fin h⊕Fin h))=>(B0.map (eval (show QRRawS2039 a b r (Fin (r-c))→ℂ from u))*N) (idx i l) d)).mulVecLin≤
          range (Nᵀ*paperRawArms2135 u (mark i)).mulVecLin) ∧
          Function.Injective ((highJointBlockPoly2227 idx (B0.map (eval (show QRRawS2039 a b r (Fin (r-c))→ℂ from u))*N)).map
            (eval (fun t=>(paperLabelMatrix2135 K0 ff) t.1 t.2))).mulVec:=by
        rcases altern with ⟨flip,low⟩|high
        · exact fbFlexibleLowArmJoint2039
            mark peer other idx hi hj hl ht dl yl dr yr u F N (paperLabelMatrix2135 K0 ff) sameF flip low
        · exact fbFlexibleTwoSidedJoint2039
            mark peer other idx hi hj hl ht dl yl dr yr u F N (paperLabelMatrix2135 K0 ff) sameF high
      obtain ⟨inc,joint⟩:=coupled
      exact ⟨B0.map (eval (show QRRawS2039 a b r (Fin (r-c))→ℂ from u))*N,K0,T,paperRawGamma1716 u,ff,k,dim,S,good,old,mode,phys,max,delta,sameS,
        by simpa only [Fintype.card_fin,pi] using dimP,by simp only [Fintype.card_fin];omega,inc,joint⟩)
  simpa only [Fintype.card_fin] using h

theorem fbFlexibleRestricted703_2039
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
    (atTop:r=expected a b c)(ha:7≤a)(hab2:a≤b)(edge:a+b-2+5≤c)(br:b≤r)(paid:2*h≤w)
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark)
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
      paper724_original_low_arms_all_gain_or_each_has_a_real_two_h_mixed_source1719 ha hab2 edge br paid cap peak g hit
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
      obtain ⟨dl,yl,dr,yr,v,N0,rad0,inj0,ran0,pass⟩:=offer q hq
      let B0:=qrFullOwnedPoly2039 (O:=Fin (r-c)) mark dl yl dr yr
      obtain ⟨u,F,N,⟨sup,own,altern⟩,layer,all,good,inj,rad,hC⟩:=
        paper_same_raw_record_full_profile_and_mixed_gains mx cap ub att G mix B0 q v N0 rad0 inj0 ran0 pass
      let K0(i:Fin r):=ker ((RectangularH3.SharedSpine.rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
      let T(i:Fin r):=Nᵀ*paperRawArms2135 u i
      obtain ⟨ff,k,dim,S,old,mode,phys,max,delta,sameS,dimP,sameF⟩:=
        paper_same_fibre_original_expanded_strong_count_data hab hcr bad mx cap peak ub u F N layer sup own inj rad hC all
      have coupled:(∀i,range (Matrix.of (fun (d:Fin (a*b-r))(l:(B⊕R)⊕(Fin h⊕Fin h))=>(B0.map (eval (show QRRawS2039 a b r (Fin (r-c))→ℂ from u))*N) (idx i l) d)).mulVecLin≤
          range (Nᵀ*paperRawArms2135 u (mark i)).mulVecLin) ∧
          Function.Injective ((highJointBlockPoly2227 idx (B0.map (eval (show QRRawS2039 a b r (Fin (r-c))→ℂ from u))*N)).map
            (eval (fun t=>(paperLabelMatrix2135 K0 ff) t.1 t.2))).mulVec:=by
        rcases altern with ⟨flip,low⟩|high
        · exact fbFlexibleLowArmJoint2039
            mark peer other idx hi hj hl ht dl yl dr yr u F N (paperLabelMatrix2135 K0 ff) sameF flip low
        · exact fbFlexibleTwoSidedJoint2039
            mark peer other idx hi hj hl ht dl yl dr yr u F N (paperLabelMatrix2135 K0 ff) sameF high
      have rawInc:=fbActualOwnedRows2039 mark peall ne allRows yy xx ll tt dl yl dr yr u N
      have inc (i:K) : range (Matrix.of (fun (d:Fin (a*b-r))(l:core⊕X)=>(B0.map (eval (show QRRawS2039 a b r (Fin (r-c))→ℂ from u))*N) (ext i l) d)).mulVecLin≤
          range (Nᵀ*paperRawArms2135 u (mark i)).mulVecLin:=by
        refine le_trans ?_ (rawInc i)
        rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
        apply Submodule.span_mono
        rintro _ ⟨s,rfl⟩
        exact ⟨Bank29.ext30 s,rfl⟩
      have joint:=Bank29.privateExtension30 idx ext (fun _ _=>rfl) pr (B0.map (eval (show QRRawS2039 a b r (Fin (r-c))→ℂ from u))*N)
         (paperLabelMatrix2135 K0 ff) coupled.2
      exact ⟨B0.map (eval (show QRRawS2039 a b r (Fin (r-c))→ℂ from u))*N,K0,T,paperRawGamma1716 u,ff,k,dim,S,good,old,mode,phys,max,delta,sameS,
        by simpa only [Fintype.card_fin,pi] using dimP,by simp only [Fintype.card_fin];omega,inc,joint⟩)
  simpa only [Fintype.card_fin] using h
#print axioms fbFlexibleRestricted703_2039

theorem fbFlexibleCycle704_2039
    {a b c r h mu p0 w p:ℕ} (hr:0<r)(ab:r≤a*b)(cr:c≤r)
    (br:b≤r)(ka:h+1≤a)(kb:h+1≤b)(bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ)(pc:p0≤c)(wp:w≤p)(pe:p≤a*b-r)(fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (E0:0<a*b-r)(top:r=expected a b c)(a7:7≤a)(abOrd:a≤b)(edge:a+b-2+5≤c)(small:w<2*h)(len:2*(h+1)-3+h≤a+b-2)
    (mark:Fin (h+1)↪Fin r)
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
      (R:=Fin (a-(h+1))) (B:=Fin (b-(h+1))) mark):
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
  have strong:=fbFlexibleRestricted703_2039
    ab cr hr bad mx pc pe fix mark peer ho gr.2 idx iy ix il it cap peak ub att top a7 abOrd edge br tw offer rem (rows-k*rem) (cc-1)
    left (by rw [Fintype.card_fin];change rows=k*rem+(rows-k*rem);omega) (by change cc=1+(cc-1);omega)
  simp only [Fintype.card_fin] at strong
  have ee:k*rem*p=k*rem*(p-w)+k*rem*w:=by rw [←Nat.mul_add,Nat.sub_add_cancel wp]
  have ee':k*w*rem=k*rem*w:=by ring
  rw [ee,ee'] at strong
  change 1+r*w-c*p+k*rem*(p-w)≤p*(a*b-r-p)
  omega
#print axioms fbFlexibleCycle704_2039
#print axioms fbFlexibleSamePeakStrong502039
end
end RectangularH3.PaperPencil
