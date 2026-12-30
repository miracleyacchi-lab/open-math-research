import Side689
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (RectangularH3.PaperPencil.HighRealRows2227 K R B) := by
  unfold RectangularH3.PaperPencil.HighRealRows2227 RectangularH3.PaperPencil.HighOff2227
  infer_instance
-- Paper724ARealLowOutgoingArmIsAsGoodAsIncomingOnTheSameAliasedGlobalMatrix1720.lean
namespace RectangularH3.PaperPencil
open Submodule LinearMap Module Matrix MvPolynomial
noncomputable section
/-- Reverse the incidence argument on the same directed shared labels.
Neither the underlying two tensor factors nor the physical F are swapped. -/
theorem paper724_incoming_coefficients_suffice_for_global_directness_on_the_same_aliases1720
    {K B R J:Type}[Fintype K][Fintype B][Fintype R][Fintype J]
    (peer:K→J↪K)(ho:∀i j,peer i j≠i)(idx:K→(B⊕R)⊕(J⊕J)↪HighRealRows2227 K R B)
    (hi:∀i b,idx i (.inl (.inl b))=.inl (i,b))(hj:∀i r,idx i (.inl (.inr r))=.inr (.inl (r,i)))
    (hl:∀i j,idx i (.inr (.inl j))=.inr (.inr ⟨(peer i j,i),ho i j⟩))
    (hr:∀i j,idx i (.inr (.inr j))=.inr (.inr ⟨(i,peer i j),Ne.symm (ho i j)⟩))
    (v:K→(B⊕R)⊕(J⊕J)→ℂ)
    (kill:∀i,(∀l,v i (.inl l)=0)→∀j,v i (.inr (.inl j))=0)
    (hg:∀t,∑i,highJointPush2227 (idx i) (v i) t=0):∀i l,v i l=0:=by
  classical
  have priv (i) (l):v i (.inl l)=0:=by
    apply high_unique_owned_coordinate2227 idx v hg
    rintro i' ((b|r)|(j|j)) h0 he <;> rcases l with l|l <;> simp only [hi,hj,hl,hr] at he <;> cases he <;> contradiction
  have gone(i)(j):v i (.inr (.inl j))=0:=kill i (priv i) j
  rintro i (l|(j|j))
  · exact priv i l
  · exact gone i j
  · apply high_unique_owned_coordinate2227 idx v hg
    rintro i' (l|(j'|j')) hn he
    · exact priv i' l
    · exact gone i' j'
    · rw [hr,hr] at he
      exact False.elim (hn (congrArg (fun t:HighRealRows2227 K R B=>match t with
        | .inr (.inr t)=>t.val.1
        | _=>i) he))

/-- The side which is zero modulo the true opposite-arm projection kills
one group of edge coefficients. The genuinely aliased cancelling equation
then kills its partners at the other owners, for both global orientations. -/
theorem paper724_either_local_full_arm_quotient_generates_actual_joint_injectivity1720
    {K B R J E H:Type}[Fintype K][Fintype B][Fintype R][Fintype J][Fintype E][Fintype H]
    [DecidableEq K][DecidableEq B][DecidableEq R]
    (peer:K→J↪K)(ho:∀i j,peer i j≠i)(idx:K→(B⊕R)⊕(J⊕J)↪HighRealRows2227 K R B)
    (hi:∀i b,idx i (.inl (.inl b))=.inl (i,b))(hj:∀i r,idx i (.inl (.inr r))=.inr (.inl (r,i)))
    (hl:∀i j,idx i (.inr (.inl j))=.inr (.inr ⟨(peer i j,i),ho i j⟩))
    (hr:∀i j,idx i (.inr (.inr j))=.inr (.inr ⟨(i,peer i j),Ne.symm (ho i j)⟩))
    (A:Matrix (HighRealRows2227 K R B) E ℂ)(M:Matrix E H ℂ)
    (W:K→Submodule ℂ (H→ℂ))(flip:Bool)
    (low:∀i j,(A*M).row (idx i (.inr (if flip then Sum.inr j else Sum.inl j)))∈W i)
    (high:∀i,LinearIndependent ℂ ((W i).mkQ ∘ (fun j:J=>(A*M).row (idx i (.inr (if flip then Sum.inl j else Sum.inr j)))))):
    Function.Injective ((highJointBlockPoly2227 idx A).map (eval (fun t=>M t.1 t.2))).mulVec:=by
  classical
  apply (high_joint_tangent_injective2227 idx A M).mpr
  intro v hg hlc
  let inR (i:K)(j:J):=(A*M).row (idx i (.inr (.inl j)))
  let outR(i:K)(j:J):=(A*M).row (idx i (.inr (.inr j)))
  have joint(i:K)(pr:∀l,v i (.inl l)=0):
      (∑j,v i (.inr (.inl j)) • inR i j)+(∑j,v i (.inr (.inr j)) • outR i j)=0:=by
    funext t;have eq:=hlc i t
    simp only [Fintype.sum_sum_type,pr,mul_zero,Finset.sum_const_zero,zero_add] at eq
    simpa only [Pi.add_apply,Pi.zero_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,inR,outR,
       Matrix.row,Matrix.mul_apply,mul_comm (v i _)] using eq
  cases flip with
  | false =>
    apply high_one_sided_joint_direct2227 peer ho idx hi hj hl hr v _ hg
    intro i pr
    have van(j:J):(W i).mkQ (inR i j)=0:=(Submodule.Quotient.mk_eq_zero _).mpr (low i j)
    have eq:=congrArg (W i).mkQ (joint i pr)
    simp only [map_add,map_sum,map_smul,van,smul_zero,Finset.sum_const_zero,zero_add,map_zero] at eq
    exact Fintype.linearIndependent_iff.mp (high i) (fun j=>v i (.inr (.inr j))) eq
  | true =>
    apply paper724_incoming_coefficients_suffice_for_global_directness_on_the_same_aliases1720 peer ho idx hi hj hl hr v _ hg
    intro i pr
    have van(j:J):(W i).mkQ (outR i j)=0:=(Submodule.Quotient.mk_eq_zero _).mpr (low i j)
    have eq:=congrArg (W i).mkQ (joint i pr)
    simp only [map_add,map_sum,map_smul,van,smul_zero,Finset.sum_const_zero,add_zero,map_zero] at eq
    exact Fintype.linearIndependent_iff.mp (high i) (fun j=>v i (.inr (.inl j))) eq
end
end RectangularH3.PaperPencil

-- Paper724ActualTwoSidedPeerRowsGiveNativeJointOnTheSameF1617.lean
namespace RectangularH3.PaperPencil
open LinearMap Module Submodule Matrix MvPolynomial
noncomputable section
/-- V24 7.24 both-high branch. No independence modulo the ENTIRE image
of AX or CY: only the original 2h labelled cross vectors at an owner
must be independent. Gives the same joint-block injectivity and tangency
as the previously accepted one-sided consumer, at the SAME N,M,F. -/
theorem paper724_original_two_sided_pairs_really_give_same_physical_joint1617
    {h a b r:ℕ}{K B R O:Type}[Fintype K][Fintype B][Fintype R][Fintype O]
    [DecidableEq K][DecidableEq B][DecidableEq R]
    (mark:K↪Fin r)(peer:K→Fin h↪K)(other:∀i j,peer i j≠i)
    (idx:K→(B⊕R)⊕(Fin h⊕Fin h)↪HighRealRows2227 K R B)
    (hi:∀i y,idx i (.inl (.inl y))=.inl (i,y))
    (hj:∀i x,idx i (.inl (.inr x))=.inr (.inl (x,i)))
    (hl:∀i j,idx i (.inr (.inl j))=.inr (.inr ⟨(peer i j,i),other i j⟩))
    (hr:∀i j,idx i (.inr (.inr j))=.inr (.inr ⟨(i,peer i j),Ne.symm (other i j)⟩))
    (dy:K→B→Fin b→ℂ)(dx:R→Fin a→ℂ)(u:HighS2135 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)(M:Matrix (Fin (a*b-r)) (Fin r) ℂ)
    (same:N*M=paperLiteralSupport1550 F)
    (pair:∀i:K,2*h≤((high_mixed_cell_probe2227
        (Sum.elim (fun j:Fin h=>(mark (peer i j),mark i)) (fun j:Fin h=>(mark i,mark (peer i j))))).map
      (eval (Sum.elim u F))).rank):
    let A:=((high_real_alias_poly2227 mark dy dx).map (eval u))*N
    (∀i,range (Matrix.of (fun (z:Fin (a*b-r))(l:(B⊕R)⊕(Fin h⊕Fin h))=>A (idx i l) z)).mulVecLin≤
      range (Nᵀ*paperRawArms2135 u (mark i)).mulVecLin) ∧
    Function.Injective ((highJointBlockPoly2227 idx A).map (eval (fun t=>M t.1 t.2))).mulVec:=by
  classical
  intro A
  refine ⟨paper_literal_four_aliases_in_original_owner_images mark peer other idx hi hj hl hr dy dx u N,?_⟩
  have back:(fun t:Fin r×(Fin a×Fin b)=>(N*ᵥ(M.col t.1)) t.2)=F:=by
    funext t;exact congrFun (congrFun same t.2) t.1
  apply (high_joint_tangent_injective2227 idx A M).mpr
  intro v global localEq
  apply high_one_sided_joint_direct2227 peer other idx hi hj hl hr v _ global
  intro i hp
  let off:Fin h⊕Fin h→HighOff2227 K:=Sum.elim (fun j=>⟨(peer i j,i),other i j⟩)
    (fun j=>⟨(i,peer i j),Ne.symm (other i j)⟩)
  let P:Matrix (Fin h⊕Fin h) (Fin r) ℂ:=(A*M).submatrix (fun j=>idx i (.inr j)) _root_.id
  have imp:(fun j:Fin h⊕Fin h=>idx i (.inr j))=(fun j=>Sum.inr (Sum.inr (off j))):=by
    funext j;rcases j with j|j
    · exact hl i j
    · exact hr i j
  let probes:Fin h⊕Fin h→Fin r×Fin r:=Sum.elim (fun j=>(mark (peer i j),mark i)) (fun j=>(mark i,mark (peer i j)))
  have pp:(fun j=> (mark (off j).val.1,mark (off j).val.2))=probes:=by funext j;cases j <;> rfl
  have B0:=high_raw_shared_support_read2227 mark dy dx u N M off
  erw [back,pp] at B0
  have exactMatrix:P=(high_mixed_cell_probe2227 probes).map (eval (Sum.elim u F)):=by
    dsimp only [P];rw [imp];exact B0
  have bound:2*h≤P.rank:=by rw [exactMatrix];exact pair i
  have li:LinearIndependent ℂ P.row:=by
    apply linearIndependent_iff_card_le_finrank_span.mpr;unfold Set.finrank
    rw [←Matrix.rank_eq_finrank_span_row]
    simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using bound
  have z:∑q:Fin h⊕Fin h,v i (.inr q) • P.row q=0:=by
    funext t
    have zz:=localEq i t
    simp only [Fintype.sum_sum_type,hp,mul_zero,Finset.sum_const_zero,zero_add] at zz
    simpa only [Fintype.sum_sum_type,Pi.zero_apply,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,P,Matrix.submatrix_apply,Matrix.row,Matrix.mul_apply,id_eq,mul_comm (v i _)] using zz
  have kill:=Fintype.linearIndependent_iff.mp li (fun q=>v i (.inr q)) z
  exact fun j=>kill (.inr j)
end
end RectangularH3.PaperPencil

-- Paper724WhenEitherOriginalArmHasSmallRankEveryActualPrefixIsIndependent1655.lean
namespace RectangularH3.PaperPencil
open LinearMap Matrix Module Submodule
noncomputable section
/-- One-sided case at an arbitrary original orientation. It uses the
actual rank of the low arm, not a-1, and thus applies when only 2h<=w
is known. Every j<=h is handled on the same marked record. -/
theorem paper724_low_original_arm_supplies_all_other_true_projected_prefixes1655
    {I V:Type}[Fintype I][AddCommGroup V][Module ℂ V][Module.Finite ℂ V]
    (a c:I→V)(h:ℕ)(room:h+finrank ℂ (span ℂ (Set.range a))≤finrank ℂ V)
    (whole:span ℂ (Set.range a)⊔span ℂ (Set.range c)=⊤)
    (sym:let W:=span ℂ (Set.range a)
      ∀j:ℕ,j≤h→∀s t:Fin j↪I,finrank ℂ (span ℂ (Set.range ((W.mkQ ∘ c) ∘ s)))=
        finrank ℂ (span ℂ (Set.range ((W.mkQ ∘ c) ∘ t)))):
    ∀j:ℕ,j≤h→∀s:Fin j↪I,LinearIndependent ℂ (((span ℂ (Set.range a)).mkQ ∘ c) ∘ s):=by
  classical
  let W:=span ℂ (Set.range a)
  have wx:W.map W.mkQ=⊥:=by
    apply le_antisymm _ bot_le
    rintro _ ⟨v,hv,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero W).mpr hv
  have full:span ℂ (Set.range (W.mkQ ∘ c))=⊤:=by
    have eq:=congrArg (Submodule.map W.mkQ) whole
    change (W⊔span ℂ (Set.range c)).map W.mkQ=(⊤:Submodule ℂ V).map W.mkQ at eq
    simpa only [Submodule.map_sup,wx,bot_sup_eq,Submodule.map_span,←Set.range_comp,Submodule.map_top,
      range_eq_top.mpr W.mkQ_surjective] using eq
  intro j jh s
  have jdim:j≤finrank ℂ (V⧸W):=by
    have dim:=W.finrank_quotient_add_finrank
    change h+finrank ℂ W≤finrank ℂ V at room
    omega
  have count:=paper724_projected_ranks_of_uniform_truncated_lists1619 c W full j s
    (fun j' hb=>sym j' (hb.trans jh))
  rw [min_eq_left jdim] at count
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  simpa only [Fintype.card_fin] using! count.symm

/-- If Y, rather than X, is the low arm, transpose the SAME raw tensor
relation to use the already accepted one-sided physical cancellation,
then transpose back. This does not transpose the parameter domain or F. -/
theorem paper724_reverse_one_sided_gain_kills_each_original_tensor_on_same_marks1655
    {A B H I:Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
    (x:I→A→ℂ)(y:I→B→ℂ)
    (phi:I→Module.Dual ℂ (A→ℂ))(psi:I→Module.Dual ℂ (B→ℂ))
    (hx:∀i j,phi i (x j)=if i=j then 1 else 0)(hy:∀i j,psi i (y j)=if i=j then 1 else 0)
    [AddCommGroup H][Module ℂ H](AX:I→(A→ℂ)→ₗ[ℂ]H)(AY:I→(B→ℂ)→ₗ[ℂ]H)
    (diag:∀i,AX i (x i)=0)
    (gain:∀i (d:I→ℂ),d i=0→(∑j,d j • (range (AY i)).mkQ (AX i (x j)))=0→∀j,d j=0)
    (u:I→A→ℂ)(v:I→B→ℂ)(ann:∀i,AX i (u i)+AY i (v i)=0)
    (sum0:(∑i,(Matrix.vecMulVec (u i) (y i)+Matrix.vecMulVec (x i) (v i)))=0):
    ∀i,Matrix.vecMulVec (u i) (y i)+Matrix.vecMulVec (x i) (v i)=0:=by
  have flipped:(∑i,(Matrix.vecMulVec (v i) (x i)+Matrix.vecMulVec (y i) (u i)))=0:=by
    have eq:=congrArg Matrix.transpose sum0
    simpa only [Matrix.transpose_sum,Matrix.transpose_add,Matrix.transpose_vecMulVec,Matrix.transpose_zero,add_comm] using eq
  have done:=paper_literal_two_arms_one_sided_direct0328 y x psi phi hy hx AY AX diag gain v u
    (fun i=>by rw [add_comm];exact ann i) flipped
  intro i
  have eq:=congrArg Matrix.transpose (done i)
  simpa only [Matrix.transpose_add,Matrix.transpose_vecMulVec,Matrix.transpose_zero,add_comm] using eq
end
end RectangularH3.PaperPencil
