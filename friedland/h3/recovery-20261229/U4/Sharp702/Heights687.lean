import Actual683
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

-- Paper724ActualBidirectionalIndependenceKillsFullOriginalTensorRelations1630.lean
namespace RectangularH3.PaperPencil
open Module LinearMap Matrix
noncomputable section
/-- The coefficient row of any true relation in the original matrix
tensor. Applying this theorem to the transpose gives its column row,
without rechoosing the selected labels or the relation. -/
theorem paper724_left_dual_reads_the_other_original_arm1630 {A B I:Type}[Fintype I][DecidableEq I]
    (x:I→A→ℂ)(y:I→B→ℂ)(phi:I→Module.Dual ℂ (A→ℂ))
    (hx:∀i j,phi i (x j)=if i=j then 1 else 0)
    (u:I→A→ℂ)(v:I→B→ℂ)
    (sum0:(∑i,(Matrix.vecMulVec (u i) (y i)+Matrix.vecMulVec (x i) (v i)))=0):
    ∀i:I,v i= -(∑j,phi i (u j) • y j):=by
  classical
  have col (b:B):(∑j,(y j b • u j + v j b • x j))=0:=by
    funext a
    have eq:=congrFun (congrFun sum0 a) b
    simpa only [Finset.sum_apply,Matrix.sum_apply,Matrix.add_apply,Matrix.vecMulVec_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.zero_apply,mul_comm] using eq
  have vc (i:I):v i= -(∑j,phi i (u j) • y j):=by
    funext b
    have test:=congrArg (phi i) (col b)
    simp only [map_sum,map_add,map_smul,map_zero,smul_eq_mul,hx,Finset.sum_add_distrib] at test
    have h:(∑j,v j b*(if i=j then (1:ℂ) else 0))=v i b:=by simp
    rw [h] at test
    rw [Pi.neg_apply]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [mul_comm,eq_neg_iff_add_eq_zero,add_comm] using test
  exact vc

/-- True paired-rank branch of 7.24. Unlike the old one-sided lemma this
does not assume projected independence modulo the entire first arm.
After reading both dual coefficient lists on the original tensor, the
actual 2h independent mixed columns kill the original coefficients. -/
theorem paper724_original_two_arm_relation_is_direct_from_both_physical_peer_columns1630
    {A B H I:Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
    (x:I→A→ℂ)(y:I→B→ℂ)(phi:I→Module.Dual ℂ (A→ℂ))(psi:I→Module.Dual ℂ (B→ℂ))
    (hx:∀i j,phi i (x j)=if i=j then 1 else 0)
    (hy:∀i j,psi i (y j)=if i=j then 1 else 0)
    [AddCommGroup H][Module ℂ H](AX:I→(A→ℂ)→ₗ[ℂ]H)(AY:I→(B→ℂ)→ₗ[ℂ]H)
    (dx:∀i,AX i (x i)=0)(dy:∀i,AY i (y i)=0)
    (both:∀i:I,LinearIndependent ℂ (Sum.elim (fun j:{j:I//j≠i}=>AX i (x j.val))
                                               (fun j:{j:I//j≠i}=>AY i (y j.val))))
    (u:I→A→ℂ)(v:I→B→ℂ)(ann:∀i,AX i (u i)+AY i (v i)=0)
    (sum0:(∑i,(Matrix.vecMulVec (u i) (y i)+Matrix.vecMulVec (x i) (v i)))=0):
    ∀i,Matrix.vecMulVec (u i) (y i)+Matrix.vecMulVec (x i) (v i)=0:=by
  classical
  have vc:=paper724_left_dual_reads_the_other_original_arm1630 x y phi hx u v sum0
  have flip:(∑i,(Matrix.vecMulVec (v i) (x i)+Matrix.vecMulVec (y i) (u i)))=0:=by
    have tr:=congrArg Matrix.transpose sum0
    simpa only [Matrix.transpose_sum,Matrix.transpose_add,Matrix.transpose_vecMulVec,Matrix.transpose_zero,add_comm] using tr
  have uc:=paper724_left_dual_reads_the_other_original_arm1630 y x psi hy v u flip
  have eliminate(i j:I)(hj:j≠i):phi i (u j)=0:=by
    let α:I→ℂ:=fun j=>psi i (v j)
    let β:I→ℂ:=fun j=>phi i (u j)
    have aa:(∑j,α j • AX i (x j))+(∑j,β j • AY i (y j))=0:=by
      have h:=ann i
      rw [uc i,vc i,map_neg,map_neg,map_sum,map_sum] at h
      simpa only [map_smul,←neg_add,neg_eq_zero,α,β] using h
    have cut (c:I→ℂ)(f:I→H)(diag:f i=0):
        (∑j,c j • f j)=∑j:{j:I//j≠i},c j.val • f j.val:=by
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun j=>c j • f j) i,diag,smul_zero,zero_add]
    rw [cut α (fun j=>AX i (x j)) (dx i),cut β (fun j=>AY i (y j)) (dy i)] at aa
    let weights:({j:I//j≠i}⊕{j:I//j≠i})→ℂ:=
      Sum.elim (fun j=>α j.val) (fun j=>β j.val)
    have relation:∑j,weights j • (Sum.elim (fun t:{j:I//j≠i}=>AX i (x t.val))
        (fun t:{j:I//j≠i}=>AY i (y t.val)) j)=0:=by
      simpa only [Fintype.sum_sum_type,weights,Sum.elim_inl,Sum.elim_inr] using aa
    exact Fintype.linearIndependent_iff.mp (both i) weights relation (.inr ⟨j,hj⟩)
  have diagv (i:I):v i=-(phi i (u i) • y i):=by
    rw [vc]
    congr 1
    refine Finset.sum_eq_single i (fun j _ hj=>by simp [eliminate i j hj]) ?_
    simp
  let l (i:I):=u i-phi i (u i) • x i
  have tensor (i:I):Matrix.vecMulVec (u i) (y i)+Matrix.vecMulVec (x i) (v i)=Matrix.vecMulVec (l i) (y i):=by
    rw [diagv]
    ext a b
    simp only [l,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.add_apply,Pi.neg_apply]
    ring
  have suml:(∑i,Matrix.vecMulVec (l i) (y i))=0:=by
    have eq:=sum0
    conv at eq =>
      lhs;arg 2;intro i;rw [tensor i]
    exact eq
  have hl(i:I):l i=0:=by
    funext a
    have eq:(∑j,l j a • y j)=0:=by
      funext b;have h:=congrFun (congrFun suml a) b
      simpa only [Finset.sum_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.zero_apply] using h
    have h:=congrArg (psi i) eq
    simp only [map_sum,map_smul,map_zero,smul_eq_mul,hy] at h
    simpa using h
  intro i
  rw [tensor,hl]
  ext a b;simp [Matrix.vecMulVec]
end
end RectangularH3.PaperPencil

-- Paper724BothArmsAtTheTrueRadialQuotientFromTheUnchangedExteriorLemma1631.lean
namespace RectangularH3.PaperPencil
open Module LinearMap Matrix Submodule
noncomputable section
/-- Preserve the old radial elimination and the physical outer-coefficient
lemma. Its tensor-directness consumer is now a separate port, allowing
both arms of 7.24 to be used on exactly the same representatives. -/
theorem paper724_direct_modulo_radial_from_exact_original_tensors1631
    {A B E I RR H:Type} [Fintype A] [Fintype B] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype RR] [DecidableEq RR] [AddCommGroup H] [Module ℂ H]
    (s:I↪RR) (x:RR→A→ℂ) (y:RR→B→ℂ) (N:Matrix (A×B) E ℂ)
    (rad:range N.mulVecLin=ker (Matrix.of (fun (i:RR) (t:A×B)=>x i t.1*y i t.2)).mulVecLin)
    (AX:I→(A→ℂ)→ₗ[ℂ]H) (AY:I→(B→ℂ)→ₗ[ℂ]H)
    (diagX:∀i,AX i (x (s i))=0)
    (direct:∀(u:I→A→ℂ)(v:I→B→ℂ),(∀i,AX i (u i)+AY i (v i)=0)→
      (∑i,(Matrix.vecMulVec (u i) (y (s i))+Matrix.vecMulVec (x (s i)) (v i)))=0→
      ∀i,Matrix.vecMulVec (u i) (y (s i))+Matrix.vecMulVec (x (s i)) (v i)=0)
    (outside:∀(u:I→A→ℂ)(v:I→B→ℂ)(lam:{j:RR//j∉Set.range s}→ℂ),
      (∑i:I,(Matrix.vecMulVec (u i) (y (s i))+Matrix.vecMulVec (x (s i)) (v i)))=
      ∑j:{j:RR//j∉Set.range s},lam j • Matrix.vecMulVec (x j.val) (y j.val)→lam=0)
    (u:I→A→ℂ) (v:I→B→ℂ) (ann:∀i,AX i (u i)+AY i (v i)=0)
    (rel: (∑i,Nᵀ*ᵥ(fun t:A×B=>u i t.1*y (s i) t.2+x (s i) t.1*v i t.2))=0):
    ∀i,Nᵀ*ᵥ(fun t:A×B=>u i t.1*y (s i) t.2+x (s i) t.1*v i t.2)=0:=by
  classical
  let R:Matrix RR (A×B) ℂ:=Matrix.of (fun i t=>x i t.1*y i t.2)
  have hN:range Rᵀ.mulVecLin=ker Nᵀ.mulVecLin:=paper_full_radial_primal_kernel_p60 R N rad
  let raw(i:I):A×B→ℂ:=fun t=>u i t.1*y (s i) t.2+x (s i) t.1*v i t.2
  have mem:(∑i,raw i)∈range Rᵀ.mulVecLin:=by
    rw [hN];apply mem_ker.mpr
    rw [map_sum];exact rel
  obtain ⟨lam,hLam⟩:=mem
  have full:(∑i:I,(Matrix.vecMulVec (u i) (y (s i))+Matrix.vecMulVec (x (s i)) (v i)))=
      ∑j:RR,lam j • Matrix.vecMulVec (x j) (y j):=by
    ext a b
    have e:=congrFun hLam (a,b)
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,R,Matrix.of_apply,Finset.sum_apply,raw] at e
    simpa only [Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,mul_comm] using e.symm
  have split:
      (∑i:I,lam (s i) • Matrix.vecMulVec (x (s i)) (y (s i)))+
      (∑j:{j:RR//j∉Set.range s},lam j.val • Matrix.vecMulVec (x j.val) (y j.val))=
      ∑j:RR,lam j • Matrix.vecMulVec (x j) (y j):=by
    let e: (↥(Set.range s) ⊕ {j:RR//j∉Set.range s}) ≃ RR:=Equiv.sumCompl (fun j:RR=>j∈Set.range s)
    let v (j:RR):=lam j • Matrix.vecMulVec (x j) (y j)
    have eq:=Fintype.sum_equiv e (fun j=>v (e j)) v (fun _=>rfl)
    rw [Fintype.sum_sum_type] at eq
    have a:=Fintype.sum_equiv (Equiv.ofInjective s s.injective)
      (fun i:I=>lam (s i) • Matrix.vecMulVec (x (s i)) (y (s i)))
      (fun j:↥(Set.range s)=>lam j.val • Matrix.vecMulVec (x j.val) (y j.val)) (fun _=>rfl)
    rw [a];exact eq
  let up(i:I):A→ℂ:=u i-lam (s i) • x (s i)
  have same (i:I): Matrix.vecMulVec (up i) (y (s i))+Matrix.vecMulVec (x (s i)) (v i)=
      (Matrix.vecMulVec (u i) (y (s i))+Matrix.vecMulVec (x (s i)) (v i))-lam (s i) • Matrix.vecMulVec (x (s i)) (y (s i)):=by
    ext a b;simp only [up,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.smul_apply];ring
  have out:(∑i:I,(Matrix.vecMulVec (up i) (y (s i))+Matrix.vecMulVec (x (s i)) (v i)))=
      ∑j:{j:RR//j∉Set.range s},lam j.val • Matrix.vecMulVec (x j.val) (y j.val):=by
    simp only [same,Finset.sum_sub_distrib]
    rw [full,←split];abel
  have zero:=outside up v (fun j=>lam j.val) out
  have tot:(∑i:I,(Matrix.vecMulVec (up i) (y (s i))+Matrix.vecMulVec (x (s i)) (v i)))=0:=by
    rw [out]
    apply Finset.sum_eq_zero;intro j _
    have eq:=congrFun zero j
    change lam j.val=0 at eq
    rw [eq,zero_smul]
  have ann' (i:I):AX i (up i)+AY i (v i)=0:=by simp [up,diagX,ann]
  have vanish:=direct up v ann' tot
  intro i
  have killed:Nᵀ*ᵥ Rᵀ.col (s i)=0:=by
    change Nᵀ.mulVecLin (Rᵀ.col (s i))=0
    apply mem_ker.mp
    rw [←hN,Matrix.range_mulVecLin];exact Submodule.subset_span ⟨_,rfl⟩
  have flat:raw i=(fun t:A×B=>up i t.1*y (s i) t.2+x (s i) t.1*v i t.2)+lam (s i) • Rᵀ.col (s i):=by
    funext t;simp only [raw,up,R,Matrix.col_apply,Matrix.transpose_apply,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply];ring
  have zz:(fun t:A×B=>up i t.1*y (s i) t.2+x (s i) t.1*v i t.2)=0:=by
    funext t;have h:=congrFun (congrFun (vanish i) t.1) t.2
    simpa only [Function.comp_apply,Matrix.add_apply,Matrix.vecMulVec_apply,Pi.zero_apply,Matrix.zero_apply] using h
  change Nᵀ*ᵥraw i=0
  rw [flat,zz,zero_add]
  change Nᵀ.mulVecLin (lam (s i) • Rᵀ.col (s i))=0
  rw [map_smul,show Nᵀ.mulVecLin (Rᵀ.col (s i))=0 from killed,smul_zero]
end
end RectangularH3.PaperPencil

-- Paper724NativeTwoSidedPairRankClosesTheSameRealNondyingOwnerSum1631.lean
namespace RectangularH3.PaperPencil
open Module Matrix LinearMap MvPolynomial RectangularH3.SharedSpine
noncomputable section
/-- The original H_j: S_i = S∩im(T_i) are the physical subspaces in the
same radial quotient N and at the same F; their sum is direct. -/
theorem paper724_nondying_original_owner_directness_from_native_joint_rank1631 {a b r e:ℕ}{O I:Type} [Fintype O] [Fintype I] [DecidableEq I]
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
    (pair:∀i:I,2*Fintype.card {j:I//j≠i}≤((high_mixed_cell_probe2227
      (Sum.elim (fun j:{j:I//j≠i}=>(s j.val,s i)) (fun j:{j:I//j≠i}=>(s i,s j.val)))).map
      (eval (Sum.elim u F))).rank):
    let T (i:Fin r):=Nᵀ*paperRawArms2135 u i
    let S:=paperPhysicalS2135 T M
    let V(i:I):=S⊓range (T (s i)).mulVecLin
    (∀z:(∀i,V i),(∑i,(z i).val)=0→∀i,(z i).val=0) ∧
      (∑i,finrank ℂ (V i))≤finrank ℂ (⨆i,V i : Submodule ℂ (Fin e→ℂ)):=by
  classical
  intro T S V
  choose X Y rx ry dx dy _ using fun i:I=>high_origin_owner_span2227 u F hF (s i)
  have both(i:I):LinearIndependent ℂ (Sum.elim
      (fun j:{j:I//j≠i}=>X i (paperRawX1716 u (s j.val)))
      (fun j:{j:I//j≠i}=>Y i (paperRawY1716 u (s j.val)))):=by
    let J:={j:I//j≠i}
    let xy:J⊕J→Fin r×Fin r:=Sum.elim (fun j=>(s j.val,s i)) (fun j=>(s i,s j.val))
    let M0:=(high_mixed_cell_probe2227 xy).map (eval (Sum.elim u F))
    have li:LinearIndependent ℂ M0.row:=by
      apply linearIndependent_iff_card_le_finrank_span.mpr;unfold Set.finrank
      rw [←Matrix.rank_eq_finrank_span_row]
      simpa only [Fintype.card_sum,two_mul] using pair i
    have eq:M0.row=Sum.elim (fun j:J=>X i (paperRawX1716 u (s j.val)))
                               (fun j:J=>Y i (paperRawY1716 u (s j.val))):=by
      funext j l
      rw [show M0=_ from high_mixed_cell_read2227 xy u F]
      rcases j with j|j
      · exact (rx i _ _).symm
      · exact (ry i _ _).symm
    rwa [eq] at li
  have direct (z:∀i,V i) (h:(∑i,(z i).val)=0) : ∀i,(z i).val=0:=by
    choose l v lift ann using fun i:I=>paper_original_si_literal_two_arm_lift0334 u N M F rad supp (s i)
      (X i) (Y i) (rx i) (ry i) (z i).val (z i).property
    have rel: (∑i,Nᵀ*ᵥ(fun t:Fin a×Fin b=>l i t.1*paperRawY1716 u (s i) t.2+paperRawX1716 u (s i) t.1*v i t.2))=0:=by
      simpa only [lift] using h
    have direct0:=paper724_original_two_arm_relation_is_direct_from_both_physical_peer_columns1630
        (paperRawX1716 u ∘ s) (paperRawY1716 u ∘ s) phi psi hx hy X Y dx dy both
    have zero:=paper724_direct_modulo_radial_from_exact_original_tensors1631 s (paperRawX1716 u) (paperRawY1716 u) N
      rad X Y dx direct0 outside l v ann rel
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

-- Paper724TrueSmallerCrossFamiliesFromTheSameAllPeerRawRank1632.lean
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial
noncomputable section
/-- Full original paired rank restricts to every smaller genuine peer
family. The selected row permutation is the SAME on incoming/outgoing
rows. No lower rank on a fresh physical point is introduced. -/
theorem paper724_small_original_joint_rank_from_full_peers_on_this_same_F1632
    {a b r h:ℕ}{O J:Type}[Fintype J]
    (u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)(i:Fin r)(s:J↪Fin r)
    (other:∀j,s j≠i)(room:h+1≤r)(size:Fintype.card J≤h)
    (H:∀p:Fin h↪Fin r,(∀j,p j≠i)→2*h≤((high_mixed_cell_probe2227
      (Sum.elim (fun j:Fin h=>(p j,i)) (fun j:Fin h=>(i,p j)))).map (eval (Sum.elim u F))).rank):
    2*Fintype.card J≤((high_mixed_cell_probe2227
      (Sum.elim (fun j:J=>(s j,i)) (fun j:J=>(i,s j)))).map (eval (Sum.elim u F))).rank:=by
  classical
  obtain ⟨p,e,hp,restrict⟩:=paper_native_complete_selected_peers i s other size
    (by simpa only [Fintype.card_fin] using room)
  let big:Fin h⊕Fin h→Fin r×Fin r:=Sum.elim (fun j=>(p j,i)) (fun j=>(i,p j))
  let sm:J⊕J→Fin r×Fin r:=Sum.elim (fun j=>(s j,i)) (fun j=>(i,s j))
  let f:J⊕J→Fin h⊕Fin h:=Sum.map e e
  have inj:Function.Injective f:=by
    intro x y eq
    cases x with
    | inl x=>cases y with
      | inl y=>exact congrArg Sum.inl (e.injective (Sum.inl.inj eq))
      | inr y=>exact False.elim (Sum.inl_ne_inr eq)
    | inr x=>cases y with
      | inl y=>exact False.elim (Sum.inr_ne_inl eq)
      | inr y=>exact congrArg Sum.inr (e.injective (Sum.inr.inj eq))
  let B:=(high_mixed_cell_probe2227 big).map (eval (Sum.elim u F))
  let S:=(high_mixed_cell_probe2227 sm).map (eval (Sum.elim u F))
  have idx(j:J⊕J):sm j=big (f j):=by
    rcases j with j|j <;> simp only [sm,big,f,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,restrict]
  have li:LinearIndependent ℂ B.row:=by
    apply linearIndependent_iff_card_le_finrank_span.mpr;unfold Set.finrank
    rw [←Matrix.rank_eq_finrank_span_row]
    simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using H p hp
  have eq:S.row=B.row ∘ f:=by
    funext j l
    change S j l=B (f j) l
    rw [show S=_ from high_mixed_cell_read2227 sm u F,show B=_ from high_mixed_cell_read2227 big u F]
    simp only [Function.comp_apply,Matrix.row,Matrix.of_apply,idx]
  have si:LinearIndependent ℂ S.row:=eq.symm ▸ (li.comp f inj)
  change 2*Fintype.card J≤S.rank
  rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card si,Fintype.card_sum,two_mul]
end
end RectangularH3.PaperPencil

-- Paper724ActualNondyingOwnerSumsForAllPrefixesFromJointPairRank1632.lean
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
/-- The true living H_j for all j from the BOTH-HIGH branch of V24 7.24:
no demand for h independent outgoing peers MODULO THE WHOLE first arm.
The original Γ,F,N,M, given ranks at the same point, and the original
support/arm spaces remain unchanged through all prefixes. -/
theorem paper724_actual_nondying_Hj_for_every_prefix_from_joint_pair_rank1632 {h:ℕ} {a b r:ℕ} (a0:0<a) (b0:0<b) (ar:a≤r) (hr:h+1≤r)
    (hab:r≤a*b) (width:a+b-2≤a*b-r):
    ∃q:MvPolynomial (PaperPairOnly2135 a b r) ℂ,q≠0 ∧
      ∀(O:Type) [Fintype O] (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)
      (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ) (M:Matrix (Fin (a*b-r)) (Fin r) ℂ)
      (w:ℕ),eval (u ∘ Sum.inl) q≠0 → Function.Injective N.mulVec →
      range N.mulVecLin=ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin→
      N*M=paperLiteralSupport1550 F→((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0→
      (∀i (v:Fin h↪Fin r),(∀j,v j≠i)→2*h≤((high_mixed_cell_probe2227 (Sum.elim
        (fun j:Fin h=>(v j,i)) (fun j:Fin h=>(i,v j)))).map (eval (Sum.elim u F))).rank) →
      let T(i:Fin r):=Nᵀ*paperRawArms2135 u i
      let S:=paperPhysicalS2135 T M
      (∀i,(Mᵀ*T i).rank=w)→
      ∀j:Fin (min a (min b r)),let n:=j.val+1
        n≤h+1→∀s:Fin n↪Fin r,∀Z:Submodule ℂ (Fin (a*b-r)→ℂ),
        0<finrank ℂ (Z⊓⨅i,ker (T (s i))ᵀ.mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ))→
        n*(a+b-2-w)≤finrank ℂ (⨆i,S⊓range (T (s i)).mulVecLin :Submodule ℂ (Fin (a*b-r)→ℂ)):=by
  classical
  obtain ⟨q,nq,all⟩:=paper_same_marked_open_for_all_early_arms a0 b0 ar hab width
  refine ⟨q,nq,?_⟩
  intro O _ u F N M w hq hi rad supp kerF big T S hW j n ncap s Z pos
  obtain ⟨full,each,guard⟩:=all O u N hq hi M w hW
  obtain ⟨⟨phi,hphi⟩,⟨psi,hpsi⟩,outside⟩:=guard j s Z pos
  have gr(i:Fin n):2*Fintype.card {j:Fin n//j≠i}≤((high_mixed_cell_probe2227
      (Sum.elim (fun j:{j:Fin n//j≠i}=>(s j.val,s i)) (fun j:{j:Fin n//j≠i}=>(s i,s j.val)))).map (eval (Sum.elim u F))).rank:=by
    let small: {j:Fin n//j≠i}↪Fin r:=(Function.Embedding.subtype (fun j:Fin n=>j≠i)).trans s
    have bound:Fintype.card {j:Fin n//j≠i}≤h:=by
      rw [Fintype.card_subtype_compl (fun j:Fin n=>j=i),Fintype.card_subtype_eq,Fintype.card_fin];omega
    exact paper724_small_original_joint_rank_from_full_peers_on_this_same_F1632 u F (s i) small
      (fun j hh=>j.property (s.injective hh)) hr bound (big (s i))
  have sum:=(paper724_nondying_original_owner_directness_from_native_joint_rank1631 s u F N M rad supp phi psi hphi hpsi outside kerF gr).2
  calc n*(a+b-2-w)=∑_i:Fin n,(a+b-2-w):=by simp
       _≤∑i:Fin n,finrank ℂ (S⊓range (T (s i)).mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ)):=Finset.sum_le_sum (fun i _=>each (s i))
       _≤_:=sum
end
end RectangularH3.PaperPencil
