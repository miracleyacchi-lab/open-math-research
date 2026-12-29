import Actual683
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

-- Paper724UniformTruncatedProjectedRankAtEveryRealOwner1619.lean
namespace RectangularH3.PaperPencil
open Module LinearMap Submodule
noncomputable section
/-- In 7.24 we compare all lists only up to the smaller of the requested
length and the actual dimension. Thus symmetry of every such physical
sublist suffices, even if the u projected values are already saturated. -/
theorem paper724_projected_ranks_of_uniform_truncated_lists1619
    {I V:Type}[Fintype I][AddCommGroup V][Module ℂ V][FiniteDimensional ℂ V]
    (y:I→V)(W:Submodule ℂ V)
    (full:span ℂ (Set.range (W.mkQ ∘ y))=⊤)
    (n:ℕ)(s:Fin n↪I)
    (sym:∀(j:ℕ),j≤n→∀(a b:Fin j↪I),
      finrank ℂ (span ℂ (Set.range ((W.mkQ ∘ y) ∘ a)))=
      finrank ℂ (span ℂ (Set.range ((W.mkQ ∘ y) ∘ b)))):
    finrank ℂ (span ℂ (Set.range ((W.mkQ ∘ y) ∘ s)))=min n (finrank ℂ (V⧸W)):=by
  classical
  let t:=min n (finrank ℂ (V⧸W))
  let f:=W.mkQ ∘ y
  have nt:t≤n:=min_le_left _ _
  have wt:t≤finrank ℂ (V⧸W):=min_le_right _ _
  obtain ⟨d,mem,_,indep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range f)
  choose ix read using mem
  have ht : t≤finrank ℂ (span ℂ (Set.range f)) := by
    rw [show span ℂ (Set.range f)=⊤ from full,finrank_top];exact wt
  let a : Fin t ↪ I :=
    ⟨ix ∘ Fin.castLEEmb ht,fun i j eq=> (Fin.castLEEmb ht).injective
      (indep.injective (((read _).symm.trans (congrArg f eq)).trans (read _)))⟩
  have ind : LinearIndependent ℂ (f ∘ a) := by
    have eq : f ∘ a=d ∘ Fin.castLEEmb ht:=funext (fun k=>read _)
    rw [eq]
    exact indep.comp _ (Fin.castLEEmb ht).injective
  let b:Fin t↪I:=(Fin.castLEEmb nt).trans s
  have rng:span ℂ (Set.range (f ∘ b))≤span ℂ (Set.range (f ∘ s)):=by
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨(Fin.castLEEmb nt) i,rfl⟩
  have ha:finrank ℂ (span ℂ (Set.range (f ∘ a)))=t:=by
    simpa only [Fintype.card_fin] using (finrank_span_eq_card ind)
  have bt:finrank ℂ (span ℂ (Set.range (f ∘ b)))=t:=(sym t nt b a).trans ha
  apply Nat.le_antisymm
  · apply le_min
    · simpa only [Fintype.card_fin] using! (finrank_range_le_card (R:=ℂ) (f ∘ s))
    · exact Submodule.finrank_le _
  · exact bt.symm.le.trans (Submodule.finrank_mono rng)

/-- Exact obstruction of the paper: in the both-high branch an arm cannot
vanish modulo the span of only u previously independent pairs. This is
unchanged if the projected values saturate before u. -/
theorem paper724_no_whole_arm_in_plain_paired_prefix1619 {u h q w:ℕ}
    (short:u<h)(qhigh:h≤q)(weight:2*h≤w)(qW:q≤w)
    (physicalDim:2*u=q+min u (w-q)):False:=by
  by_cases su:u≤w-q
  · rw [Nat.min_eq_left su] at physicalDim;omega
  · rw [Nat.min_eq_right (by omega)] at physicalDim;omega
end
end RectangularH3.PaperPencil

-- Paper724OneArmCannotDisappearModuloAnyActualGreedyPairPrefix1620.lean
namespace RectangularH3.PaperPencil
open LinearMap Module Submodule
noncomputable section
/-- Genuine finite-dimensional calculation in the whole two-arm image V.
The 2u=q+min(u,w−q) equality is DERIVED by restricting the actual W-quotient
to the span of the selected 2u independent labelled rows; not an input. -/
theorem paper724_full_arm_cannot_vanish_after_genuine_pair_prefix1620
    {I V:Type}[Fintype I][AddCommGroup V][Module ℂ V][FiniteDimensional ℂ V]
    (A C:I→V)(h u:ℕ)(e:Fin u↪I)(short:u<h)(room:2*h≤finrank ℂ V)
    (high:h≤finrank ℂ (span ℂ (Set.range A)))
    (whole:span ℂ (Set.range A)⊔span ℂ (Set.range C)=⊤)
    (ind:LinearIndependent ℂ (Sum.elim (A ∘ e) (C ∘ e)))
    (sym:let W:=span ℂ (Set.range A)
         ∀j:ℕ,j≤u→∀(s t:Fin j↪I),
          finrank ℂ (span ℂ (Set.range ((W.mkQ ∘ C) ∘ s)))=
          finrank ℂ (span ℂ (Set.range ((W.mkQ ∘ C) ∘ t)))):
    ¬ span ℂ (Set.range A)≤span ℂ (Set.range (Sum.elim (A ∘ e) (C ∘ e))):=by
  classical
  let W:=span ℂ (Set.range A)
  let N:=span ℂ (Set.range (Sum.elim (A ∘ e) (C ∘ e)))
  intro inside
  have wx:W.map W.mkQ=⊥:=by
    apply le_antisymm _ bot_le
    rintro _ ⟨a,ha,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero W).mpr ha
  have full:span ℂ (Set.range (W.mkQ ∘ C))=⊤:=by
    rw [Set.range_comp,←Submodule.map_span]
    have eq:=congrArg (Submodule.map W.mkQ) whole
    change (W⊔span ℂ (Set.range C)).map W.mkQ=(⊤:Submodule ℂ V).map W.mkQ at eq
    simpa only [Submodule.map_sup,wx,bot_sup_eq,Submodule.map_top,range_eq_top.mpr W.mkQ_surjective] using eq
  have projected:=paper724_projected_ranks_of_uniform_truncated_lists1619 C W full u e sym
  let normal:=W.mkQ.comp N.subtype
  have kerN:ker normal=W.submoduleOf N:=by
    ext q
    change W.mkQ q.val=0 ↔ q.val∈W
    exact Submodule.Quotient.mk_eq_zero W
  have eqR:Set.range (Sum.elim (A ∘ e) (C ∘ e))=Set.range (A ∘ e)∪Set.range (C ∘ e):=by
    ext v
    constructor
    · rintro ⟨j|j,rfl⟩
      · exact Or.inl ⟨j,rfl⟩
      · exact Or.inr ⟨j,rfl⟩
    · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
      · exact ⟨.inl j,rfl⟩
      · exact ⟨.inr j,rfl⟩
  have subset:span ℂ (Set.range (A ∘ e))≤W:=by apply span_mono;exact Set.range_comp_subset_range _ _
  have killed:(span ℂ (Set.range (A ∘ e))).map W.mkQ=⊥:=
     le_antisymm ((Submodule.map_mono subset).trans_eq wx) bot_le
  have rn:range normal=span ℂ (Set.range ((W.mkQ ∘ C) ∘ e)):=by
    change range (W.mkQ.comp N.subtype)=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
    change (span ℂ (Set.range (Sum.elim (A ∘ e) (C ∘ e)))).map W.mkQ=_
    rw [eqR,span_union,Submodule.map_sup,killed,bot_sup_eq,Submodule.map_span,←Set.range_comp]
    rfl
  have dimN:finrank ℂ N=2*u:=by
    simpa only [N,Fintype.card_sum,Fintype.card_fin,two_mul] using finrank_span_eq_card ind
  have total:=normal.finrank_range_add_finrank_ker
  rw [rn,projected,kerN,(Submodule.submoduleOfEquivOfLe inside).finrank_eq,dimN] at total
  have wnat:finrank ℂ (V⧸W)=finrank ℂ V-finrank ℂ W:=by
    have hW:=W.finrank_quotient_add_finrank;omega
  rw [wnat] at total
  exact paper724_no_whole_arm_in_plain_paired_prefix1619 short high room (Submodule.finrank_le W) (total.symm.trans (Nat.add_comm _ _))
end
end RectangularH3.PaperPencil

-- Paper724EveryGenuineGreedyStepReturnsOneOriginalListOfAllPeerPairs1626.lean
namespace RectangularH3.PaperPencil
open Module LinearMap Submodule
noncomputable section
/-- Add one real two-direction pair. Its label is forced to be new by
independence in the original quotient. There is no separate freedom to
change the marked X and Y lists, kernel, or the ambient point. -/
theorem paper724_prepend_original_quotient_pair1626 {I V:Type}
    [AddCommGroup V][Module ℂ V]{u:ℕ}(P:I→Fin 2→V)(e:Fin u↪I)
    (prev:LinearIndependent ℂ (fun v:Fin u×Fin 2=>P (e v.1) v.2))
    (k:I)(newPair:let N:=span ℂ (Set.range (fun v:Fin u×Fin 2=>P (e v.1) v.2))
          LinearIndependent ℂ (N.mkQ ∘ P k)):
    ∃g:Fin (u+1)↪I,g 0=k ∧ (∀j:Fin u,g j.succ=e j) ∧
      LinearIndependent ℂ (fun v:Fin (u+1)×Fin 2=>P (g v.1) v.2):=by
  classical
  let N:=span ℂ (Set.range (fun v:Fin u×Fin 2=>P (e v.1) v.2))
  have hn:LinearIndependent ℂ (N.mkQ ∘ P k):=newPair
  have gone(j:Fin u)(t:Fin 2):N.mkQ (P (e j) t)=0:=
    (Submodule.Quotient.mk_eq_zero N).mpr (subset_span ⟨(j,t),rfl⟩)
  have fresh:k∉Set.range e:=by
    rintro ⟨j,rfl⟩
    exact hn.ne_zero 0 (gone j 0)
  let g:Fin (u+1)↪I:=⟨Fin.cons k e,Fin.cons_injective_of_injective fresh e.injective⟩
  have g0:g 0=k:=rfl
  have gs(j:Fin u):g j.succ=e j:=by simp [g]
  refine ⟨g,g0,gs,?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro z eq v
  have total:(∑t:Fin 2,z (0,t) • P k t)+(∑j:Fin u,∑t:Fin 2,z (j.succ,t) • P (e j) t)=0:=by
    simpa only [Fintype.sum_prod_type,Fin.sum_univ_succ,g0,gs] using eq
  have survive:∑t:Fin 2,z (0,t) • (N.mkQ ∘ P k) t=0:=by
    have hh:=congrArg N.mkQ total
    simpa only [map_add,map_sum,map_smul,Function.comp_apply,gone,smul_zero,
      Finset.sum_const_zero,add_zero,map_zero] using hh
  have head:=Fintype.linearIndependent_iff.mp hn (fun t=>z (0,t)) survive
  have rest:∑v:Fin u×Fin 2,z (v.1.succ,v.2) • P (e v.1) v.2=0:=by
    simpa only [head,zero_smul,Finset.sum_const_zero,zero_add,Fintype.sum_prod_type] using total
  have old:=Fintype.linearIndependent_iff.mp prev (fun v=>z (v.1.succ,v.2)) rest
  rcases v with ⟨i,t⟩
  exact Fin.cases (head t) (fun j=>old (j,t)) i

/-- Package the actual one-pair extension into ONE full h-label choice.
Every application of step uses the span of the already chosen pairs.
This is purely finitary and does not assume an independently selected
second list of h owners, or w≥h+a−1. -/
theorem paper724_one_complete_original_label_list_from_every_physical_pair_step1626
    {I V:Type}[AddCommGroup V][Module ℂ V](P:I→Fin 2→V)(h:ℕ)
    (step:∀(u:ℕ),u<h→∀e:Fin u↪I,
      LinearIndependent ℂ (fun v:Fin u×Fin 2=>P (e v.1) v.2)→
      ∃k:I,let N:=span ℂ (Set.range (fun v:Fin u×Fin 2=>P (e v.1) v.2))
           LinearIndependent ℂ (N.mkQ ∘ P k)):
    ∃e:Fin h↪I,LinearIndependent ℂ (fun v:Fin h×Fin 2=>P (e v.1) v.2):=by
  classical
  have all:(∀u:ℕ,u≤h→∃e:Fin u↪I,LinearIndependent ℂ (fun v:Fin u×Fin 2=>P (e v.1) v.2)):=by
    intro u;induction u with
    | zero =>
      intro _;exact ⟨⟨Fin.elim0,fun i=>Fin.elim0 i⟩,linearIndependent_empty_type⟩
    | succ u ih =>
      intro le
      obtain ⟨e,prev⟩:=ih (Nat.le_trans (Nat.le_succ u) le)
      obtain ⟨k,pair⟩:=step u (Nat.lt_of_succ_le le) e prev
      obtain ⟨g,_,_,ind⟩:=paper724_prepend_original_quotient_pair1626 P e prev k pair
      exact ⟨g,ind⟩
  exact all h le_rfl
end
end RectangularH3.PaperPencil

-- Paper724TwoHighOriginalArmsForceOneCompleteIndependentPeerFamily1636.lean
namespace RectangularH3.PaperPencil
open Module Submodule LinearMap
noncomputable section
/-- Dimensional content of the both-high branch of V24 7.24 in the real
two-arm image. The only open needed here is the already established
rank-two exclusion on physical marked pairs. Ranks of projected peer
families are uniform ONLY over the index I; for the native application
I excludes the original owner (its two contractions vanish). -/
theorem paper724_both_high_physical_arms_have_one_complete_independent_peer_family1636
    {I V:Type}[Fintype I][AddCommGroup V][Module ℂ V][Module.Finite ℂ V]
    (A C:I→V)(h:ℕ)(w:2*h≤finrank ℂ V)
    (ax:h≤finrank ℂ (span ℂ (Set.range A)))(cy:h≤finrank ℂ (span ℂ (Set.range C)))
    (all:span ℂ (Set.range A)⊔span ℂ (Set.range C)=⊤)
    (projC:∀j:ℕ,j≤h→∀s t:Fin j↪I,
      finrank ℂ (span ℂ (Set.range (((span ℂ (Set.range A)).mkQ ∘ C) ∘ s)))=
      finrank ℂ (span ℂ (Set.range (((span ℂ (Set.range A)).mkQ ∘ C) ∘ t))))
    (projA:∀j:ℕ,j≤h→∀s t:Fin j↪I,
      finrank ℂ (span ℂ (Set.range (((span ℂ (Set.range C)).mkQ ∘ A) ∘ s)))=
      finrank ℂ (span ℂ (Set.range (((span ℂ (Set.range C)).mkQ ∘ A) ∘ t))))
    (wedge:∀N:Submodule ℂ V,(¬span ℂ (Set.range A)≤N)→(¬span ℂ (Set.range C)≤N)→
      1<finrank ℂ (V⧸N)→∃i,LinearIndependent ℂ (N.mkQ ∘ (![A i,C i]:Fin 2→V))):
    ∃e:Fin h↪I,LinearIndependent ℂ (fun v:Fin h×Fin 2=>(![A (e v.1),C (e v.1)]:Fin 2→V) v.2):=by
  classical
  let P:I→Fin 2→V:=fun i=>![A i,C i]
  apply paper724_one_complete_original_label_list_from_every_physical_pair_step1626 P h
  intro u hu e independent
  let B:Fin u×Fin 2→V:=fun v=>P (e v.1) v.2
  let N:=span ℂ (Set.range B)
  let X:=Sum.elim (A ∘ e) (C ∘ e)
  let Y:=Sum.elim (C ∘ e) (A ∘ e)
  let labels:Fin u⊕Fin u→Fin u×Fin 2:=Sum.elim (fun v=>(v,0)) (fun v=>(v,1))
  have inj:Function.Injective labels:=by
    rintro (i|i) (j|j) eq <;> simp [labels] at eq ⊢ <;> assumption
  have xx:X=B ∘ labels:=by funext t;cases t <;> rfl
  have yy:Y=X ∘ (Equiv.sumComm (Fin u) (Fin u)):=by funext t;cases t <;> rfl
  have li:LinearIndependent ℂ X:=xx.symm ▸ (independent.comp labels inj)
  have li':LinearIndependent ℂ Y:=yy.symm ▸ (li.comp _ (Equiv.sumComm _ _).injective)
  have eqX:Set.range X=Set.range B:=by
    rw [xx,Set.range_comp]
    have sur:Function.Surjective labels:=by
      rintro ⟨i,t⟩;fin_cases t
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
    rw [Set.range_eq_univ.mpr sur,Set.image_univ]
  have eqY:Set.range Y=Set.range B:=by
    rw [yy,Set.range_comp,Set.range_eq_univ.mpr (Equiv.sumComm (Fin u) (Fin u)).surjective,Set.image_univ,eqX]
  have liveA:=paper724_full_arm_cannot_vanish_after_genuine_pair_prefix1620 A C h u e hu w ax all li
    (fun j hj=>projC j (hj.trans hu.le))
  have liveC:=paper724_full_arm_cannot_vanish_after_genuine_pair_prefix1620 C A h u e hu w cy ((sup_comm _ _).trans all) li'
    (fun j hj=>projA j (hj.trans hu.le))
  change ¬span ℂ (Set.range A)≤span ℂ (Set.range X) at liveA
  change ¬span ℂ (Set.range C)≤span ℂ (Set.range Y) at liveC
  rw [eqX] at liveA
  rw [eqY] at liveC
  have old:finrank ℂ N=2*u:=by
    change finrank ℂ (span ℂ (Set.range B))=_
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm u 2] using finrank_span_eq_card independent
  have rem:=N.finrank_quotient_add_finrank
  rw [old] at rem
  exact wedge N liveA liveC (by omega)
end
end RectangularH3.PaperPencil
