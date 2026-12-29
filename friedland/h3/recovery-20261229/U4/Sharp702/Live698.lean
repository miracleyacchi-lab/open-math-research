import Heights687
import Image697
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

-- Paper724EveryLivingOriginalOwnerSumIsDirectInEitherActualLowArmOrientation1724.lean
namespace RectangularH3.PaperPencil
open Module Matrix LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
/-- Convert native off-owner quotient independence on the actual low
orientation into directness of all real living owner spaces in S(N,F).
The sign flip never transposes the physical parameter domain or R0. -/
theorem paper724_every_original_living_owner_in_the_real_sum_on_either_low_arm1724 {a b r e:ℕ}{O I:Type} [Fintype O] [Fintype I] [DecidableEq I]
    (s:I↪Fin r) (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin e) ℂ) (M:Matrix (Fin e) (Fin r) ℂ)
    (rad:range N.mulVecLin=ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin)
    (supp:N*M=paperLiteralSupport1550 F)
    (phi:I→Dual ℂ (Fin a→ℂ)) (psi:I→Dual ℂ (Fin b→ℂ))
    (hx:∀i j,phi i (paperRawX1716 u (s j))=if i=j then 1 else 0)
    (hy:∀i j,psi i (paperRawY1716 u (s j))=if i=j then 1 else 0)
    (outside:∀(l:I→Fin a→ℂ)(v:I→Fin b→ℂ)(lam:{j:Fin r//j∉Set.range s}→ℂ),
      (∑i:I,(Matrix.vecMulVec (l i) (paperRawY1716 u (s i))+Matrix.vecMulVec (paperRawX1716 u (s i)) (v i)))=
      ∑j:{j:Fin r//j∉Set.range s},lam j • Matrix.vecMulVec (paperRawX1716 u j.val) (paperRawY1716 u j.val)→lam=0)
    (hF:((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0)
    (tx:span ℂ (Set.range (paperRawX1716 u))=⊤)(ty:span ℂ (Set.range (paperRawY1716 u))=⊤)
    (flip:Bool)(ind:∀i:I,
      let W:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip (s i) t u F))
      LinearIndependent ℂ (W.mkQ ∘ (fun j:{j:I//j≠i}=>paper724WholeSourceArm1635 (!flip) (s i) (s j.val) u F))):
    let T (i:Fin r):=Nᵀ*paperRawArms2135 u i
    let S:=paperPhysicalS2135 T M
    let V(i:I):=S⊓range (T (s i)).mulVecLin
    (∀z:(∀i,V i),(∑i,(z i).val)=0→∀i,(z i).val=0) ∧
      (∑i,finrank ℂ (V i))≤finrank ℂ (⨆i,V i : Submodule ℂ (Fin e→ℂ)):=by
  classical
  intro T S V
  choose X Y rx ry dx dy _ using fun i:I=>high_origin_owner_span2227 u F hF (s i)
  have xa(i:I):X i ∘ paperRawX1716 u=(fun t=>paper724WholeSourceArm1635 false (s i) t u F):=by
    funext j l;exact rx i _ l
  have ya(i:I):Y i ∘ paperRawY1716 u=(fun t=>paper724WholeSourceArm1635 true (s i) t u F):=by
    funext j l;exact ry i _ l
  have xx(i:I):span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 false (s i) t u F))=range (X i):=by
    rw [←xa i,Set.range_comp,←Submodule.map_span,tx,Submodule.map_top]
  have yy(i:I):span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 true (s i) t u F))=range (Y i):=by
    rw [←ya i,Set.range_comp,←Submodule.map_span,ty,Submodule.map_top]
  have erase(i:I){W:Submodule ℂ (Fin r→ℂ)}(V:I→Fin r→ℂ)
      (li:LinearIndependent ℂ (W.mkQ ∘ (fun j:{j:I//j≠i}=>V j.val))):
      ∀c:I→ℂ,c i=0→(∑j,c j • W.mkQ (V j))=0→∀j,c j=0:=by
    intro c ci sum j
    let term(j:I):=c j • W.mkQ (V j)
    have gone:(∑j:{j:I//¬(j≠i)},term j.val)=0:=by
      apply Finset.sum_eq_zero;intro t _;have e:t.val=i:=not_not.mp t.property;simp [term,e,ci]
    have split:=Fintype.sum_subtype_add_sum_subtype (fun j:I=>j≠i) term
    rw [gone,add_zero] at split
    have zero:=Fintype.linearIndependent_iff.mp li (fun j:{j:I//j≠i}=>c j.val) (split.trans sum)
    by_cases e:j=i
    · exact e ▸ ci
    · exact zero ⟨j,e⟩
  have phys (a':I→Fin a→ℂ) (b':I→Fin b→ℂ)
      (ann:∀i,X i (a' i)+Y i (b' i)=0)
      (zero:(∑i,(Matrix.vecMulVec (a' i) (paperRawY1716 u (s i))+Matrix.vecMulVec (paperRawX1716 u (s i)) (b' i)))=0):
      ∀i,Matrix.vecMulVec (a' i) (paperRawY1716 u (s i))+Matrix.vecMulVec (paperRawX1716 u (s i)) (b' i)=0:=by
    cases flip with
    | false =>
      apply paper_literal_two_arms_one_sided_direct0328 (paperRawX1716 u ∘ s) (paperRawY1716 u ∘ s) phi psi hx hy X Y dy _ a' b' ann zero
      intro i
      apply erase i (fun j=>Y i (paperRawY1716 u (s j)))
      have take:=ind i
      change LinearIndependent ℂ ((span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 false (s i) t u F))).mkQ ∘
        (fun j:{j:I//j≠i}=>paper724WholeSourceArm1635 true (s i) (s j.val) u F)) at take
      rw [xx i] at take
      have rep (t : Fin r) := congrFun (ya i).symm t
      simp only [rep] at take
      exact take
    | true =>
      apply paper724_reverse_one_sided_gain_kills_each_original_tensor_on_same_marks1655
        (paperRawX1716 u ∘ s) (paperRawY1716 u ∘ s) phi psi hx hy X Y dx _ a' b' ann zero
      intro i
      apply erase i (fun j=>X i (paperRawX1716 u (s j)))
      have take:=ind i
      change LinearIndependent ℂ ((span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 true (s i) t u F))).mkQ ∘
        (fun j:{j:I//j≠i}=>paper724WholeSourceArm1635 false (s i) (s j.val) u F)) at take
      rw [yy i] at take
      have rep (t : Fin r) := congrFun (xa i).symm t
      simp only [rep] at take
      exact take
  have direct (z:∀i,V i) (h:(∑i,(z i).val)=0) : ∀i,(z i).val=0:=by
    choose l v lift ann using fun i:I=>paper_original_si_literal_two_arm_lift0334 u N M F rad supp (s i)
      (X i) (Y i) (rx i) (ry i) (z i).val (z i).property
    have rel: (∑i,Nᵀ*ᵥ(fun t:Fin a×Fin b=>l i t.1*paperRawY1716 u (s i) t.2+paperRawX1716 u (s i) t.1*v i t.2))=0:=by
      simpa only [lift] using h
    have zero:=paper724_direct_modulo_radial_from_exact_original_tensors1631 s (paperRawX1716 u) (paperRawY1716 u) N
      rad X Y dx phys outside l v ann rel
    intro i;exact (lift i).symm.trans (zero i)
  refine ⟨direct,?_⟩
  let A:(∀i,V i)→ₗ[ℂ](Fin e→ℂ):=∑i,(V i).subtype.comp (LinearMap.proj i)
  have read (z:∀i,V i):A z=∑i,(z i).val:=by simp [A]
  have mem (z:∀i,V i):A z∈(⨆i,V i : Submodule ℂ (Fin e→ℂ)):=by
    rw [read];apply Submodule.sum_mem;intro i _;exact (le_iSup V i) (z i).property
  let B:=A.codRestrict (⨆i,V i : Submodule ℂ (Fin e→ℂ)) mem
  have inj:Function.Injective B:=by
    intro z z' hh
    have eq:A (z-z')=0:=by rw [map_sub];exact sub_eq_zero.mpr (congrArg Subtype.val hh)
    rw [read] at eq
    have all:=direct (z-z') eq
    apply sub_eq_zero.mp
    funext i;apply Subtype.ext;exact all i
  have lb:=LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_pi_fintype] at lb
end
end RectangularH3.PaperPencil

-- Paper724TrueMarkedGainsForEveryLivingFlagOnAnyOriginalPointSelectedByItsRealLedger1728.lean
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
/-- The actual profile and its own flag are picked later. For *every*
point meeting this one kernel test, all nondead original flag spaces
H_j gain j(L-w) for either low-arm orientation or for the two-high
case. There is no extra side-width or one-sided gain hypothesis. -/
theorem paper724_all_original_live_Hj_at_every_record_on_the_genuine_two_h_peak1728
    {a b c r h mu w:ℕ}{O:Type}[Fintype O](top:r=expected a b c)
    (ha:7≤a)(ab:a≤b)(hc:a+b-2+5≤c)(br:b≤r)(hR:h+1≤r)
    (area:r≤a*b)(edge:a+b-2≤a*b-r)(big:2*h≤w)
    (cap:∀u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank≤mu)
    (seed:∃u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank=mu):
    ∃q:MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ,
      paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q ∧
      ∀(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ),
        eval (Sum.elim u F) q≠0→paperRawPairLayer1716 mu u F→(∀i,paperRawOwnerRank1716 u F i=w)→
        ∀(N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)(M:Matrix (Fin (a*b-r)) (Fin r) ℂ),
        Function.Injective N.mulVec→ range N.mulVecLin=ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin→
        N*M=paperLiteralSupport1550 F→
        let T(i:Fin r):=Nᵀ*paperRawArms2135 u i
        let S:=paperPhysicalS2135 T M
        (∀i,(Mᵀ*T i).rank=w)→
        ∀j:Fin (min a (min b r)),let n:=j.val+1
          n≤h+1→∀s:Fin n↪Fin r,∀Z:Submodule ℂ (Fin (a*b-r)→ℂ),
          0<finrank ℂ (Z⊓⨅i,ker (T (s i))ᵀ.mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ))→
          n*(a+b-2-w)≤finrank ℂ (⨆i,S⊓range (T (s i)).mulVecLin :Submodule ℂ (Fin (a*b-r)→ℂ)):=by
  classical
  subst r
  let r:=expected a b c
  have a0:0<a:=by omega
  have b0:0<b:=by omega
  have ar:a≤r:=by dsimp only [r];omega
  obtain ⟨qg,hitg,orbit⟩:=paper724_every_flag_point_on_one_mutual_guard_preserves_all_the_original_arm_orbits1727 (h:=h) cap seed
  obtain ⟨q1,n1,axes⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651 ha ab hc br
  obtain ⟨q2,n2,toPair⟩:=paper724_true_original_kernel_and_genuine_high_arm_ranks_supply_mixed_rank1656
    (h:=h) (O:=O) ha ab hc br
  obtain ⟨q3,n3,marks⟩:=paper_same_marked_open_for_all_early_arms a0 b0 ar area edge
  obtain ⟨q4,n4,paired⟩:=paper724_actual_nondying_Hj_for_every_prefix_from_joint_pair_rank1632 a0 b0 ar hR area edge
  let A:=paperRawKernelPoly1716 a b r O
  let qm:=q1*q2*(q3*q4)
  let qr:=rename (Sum.inl:PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r O) qm
  have qr0:qr≠0:=fun z=>(mul_ne_zero (mul_ne_zero n1 n2) (mul_ne_zero n3 n4))
      ((rename_eq_zero_iff_of_injective qm Sum.inl_injective).mp z)
  obtain ⟨v,rv⟩:=id seed
  obtain ⟨d,pd,lower⟩:=high_rank_guard_at_seed2135 A v
  have hitM:paperKernelHit1550 A mu (rename Sum.inl qr):=
    high_raw_test_hit2135 A mu d (fun z=>pd (z ▸ map_zero _)) (fun u nz=>le_antisymm (cap u) (rv ▸ lower u nz)) qr qr0
  refine ⟨qg*(rename Sum.inl qr : MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ),paper_actual_kernel_test_product1550 A mu cap _ _ hitg hitM,?_⟩
  intro u F pass layer ow N M inj rad supp T S rw0
  erw [map_mul,mul_ne_zero_iff] at pass
  obtain ⟨pre,pair⟩:=orbit u F layer pass.1
  have qs:(eval (u ∘ Sum.inl) q1≠0 ∧ eval (u ∘ Sum.inl) q2≠0) ∧
      (eval (u ∘ Sum.inl) q3≠0 ∧ eval (u ∘ Sum.inl) q4≠0):=by
    have passM:=pass.2
    erw [eval_rename] at passM
    change eval u (rename Sum.inl qm)≠0 at passM
    erw [eval_rename] at passM
    unfold qm at passM
    erw [map_mul,map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at passM
    exact passM
  obtain ⟨tx,ty,_⟩:=axes (u ∘ Sum.inl) qs.1.1
  obtain ⟨_,each,guard⟩:=marks O u N qs.2.1 inj M w rw0
  let anchor:Fin r:=⟨0,by dsimp only [r];omega⟩
  have whenLow(flip:Bool)(small:∀o:Fin r,paper724WholeRank1657 u F o flip<h):
      ∀j:Fin (min a (min b r)),let n:=j.val+1
        n≤h+1→∀s:Fin n↪Fin r,∀Z:Submodule ℂ (Fin (a*b-r)→ℂ),
        0<finrank ℂ (Z⊓⨅i,ker (T (s i))ᵀ.mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ))→
        n*(a+b-2-w)≤finrank ℂ (⨆i,S⊓range (T (s i)).mulVecLin :Submodule ℂ (Fin (a*b-r)→ℂ)):=by
    intro j n bound s Z pos
    obtain ⟨⟨phi,px⟩,⟨psi,py⟩,outside⟩:=guard j s Z pos
    have ind (i:Fin n):
        let W:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip (s i) t u F))
        LinearIndependent ℂ (W.mkQ ∘ (fun l:{j:Fin n//j≠i}=>paper724WholeSourceArm1635 (!flip) (s i) (s l.val) u F)):=by
      intro W
      let J:={j:Fin n//j≠i}
      let m:=Fintype.card J
      have mb:m≤h:=by
        dsimp only [m,J]
        rw [Fintype.card_subtype_compl (fun j:Fin n=>j=i),Fintype.card_subtype_eq,Fintype.card_fin];omega
      let e:=Fintype.equivFin J
      let sub:J↪Fin r:=(Function.Embedding.subtype (fun j:Fin n=>j≠i)).trans s
      let p:Fin m↪Fin r:=e.symm.toEmbedding.trans sub
      have ne:∀t,p t≠s i:=fun t eq=>(e.symm t).property (s.injective eq)
      have ok:h+paper724WholeRank1657 u F (s i) flip≤paperRawOwnerRank1716 u F (s i):=by rw [ow];have := small (s i);omega
      have whole:=paper724_one_original_low_owner_all_prefixes_really_gain_in_its_native_matrix1714
        u F (s i) layer.2 tx ty flip ok (fun j'=>pre j' flip (s i) (s i)) m mb p ne
      have good:=whole.1.comp e e.injective
      simpa only [p,sub,Function.comp_def,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,
        Function.Embedding.subtype_apply] using! good
    have sum:=(paper724_every_original_living_owner_in_the_real_sum_on_either_low_arm1724 s u F N M rad supp
       phi psi px py outside layer.2 tx ty flip ind).2
    calc n*(a+b-2-w)=∑_i:Fin n,(a+b-2-w):=by simp
         _≤∑i:Fin n,finrank ℂ (S⊓range (T (s i)).mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ)):=Finset.sum_le_sum (fun i _=>each (s i))
         _≤_:=sum
  rcases paper724_one_and_the_same_low_orientation_or_all_owners_genuinely_high1657 u F anchor pre with low|low|high
  · exact whenLow false low
  · exact whenLow true low
  · obtain ⟨e,ne,full⟩:=toPair u F anchor qs.1.2 layer.2 (by rw [ow];exact big) (high anchor) (fun j fl=>pre j fl anchor anchor)
    apply paired O u F N M w qs.2.2 inj rad supp layer.2 _ rw0
    intro i s ns
    exact ((pair i anchor s e ns ne).trans full).ge
end
end RectangularH3.PaperPencil
