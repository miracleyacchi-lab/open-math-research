import Official702
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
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
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module MvPolynomial RectangularH3.SharedSpine
noncomputable section
/-- Keep the multiplicity of the actual ordered aliases. Pair h peers
    at a genuine 2h peak and retain one private coordinate for each
    remaining peer, using the original graph from Bank29. -/
theorem restricted703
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
#print axioms restricted703
end
end RectangularH3.PaperPencil

