import U2OneCommonTrueZeroPrivateMarkTableSimultaneouslyKeepsTheActualNativeQuotientDimensionAndPaysOriginalComplexFourteenOnEveryPostmarkDirectionAndEveryLabellingDec27Correction7
import U2OnTheSameOriginalPhysicalPrecutPointBeforeAnySenderAndReceiverChoiceEveryTrueOwnerIsItsActualFullBankAndAllBudgetedSubrowsAreIndependentDec26
import U2TheActualSenderKernelReallyHasDimensionDMinusSOnTheOneOriginalBeforeMarkFullSparkBankDec27UsingTypedFullSparkOverOriginalFieldR3
namespace RectangularH3.Gale
open Matrix Module Submodule MvPolynomial Set
open scoped BigOperators
noncomputable section
/-- Actual unrounded d=7,s=4,t=3 small physical chart at (14,55,630;696).
There is ONE ordinary nonzero pivot and ONE mark table, indexed only by
true receiver row/owner/slot, used for 30 rows and ALL allowed local
11-sender/10-receiver labellings. Labels and sender vectors may be chosen
afterwards.  This is local: generic transfer to 696 original pairs, the final
coefficient map and W193/#133 do not follow from this proposition alone. -/
theorem u2_on_the_original_fourteen_fiftyfive_chart_all_thirty_receiver_quotients_have_exact_dimension_four_and_all_true_three_dimensional_senders_surject_onto_each_with_the_same_cut_table_dec27 :
 ∃(v:Fin 55→ℂ)(root:(Unit⊕Fin 18)↪Fin 55)(ord:Fin 74≃M2OwnerOut6592135 55 18)
   (ω:M2OwnerVars6592135 55 18→ℂ)(w:Fin 55×Fin 18→Fin 74→ℂ)
   (Z:((Fin 30×Fin 55)×(Fin 7×Fin 18))→ℂ),
 Function.Injective v ∧ (∀i,v i≠0) ∧ IsUnit (((u2SmallActualFM1357.map (eval ω)).submatrix root id).det) ∧
 (∀g,span ℂ (range (fun y=>w (g,y)))=span ℂ (range (fun y i=>eval ω (m2PhysOwnerGen6592135 v g y (ord i))))) ∧
 ∀(row:Fin 30)(lab:(Fin 11⊕Fin 10)↪Fin 55),
 let A:=fun (g:Fin 11)(l:Fin 7)=>w (lab (.inl g),Fin.castLEEmb (by decide:7≤18) l)
 let D:Matrix (Fin 74) (Fin 11×Fin 7) ℂ:=fun e q=>A q.1 q.2 e
 let B:=fun q:Fin 10×Fin 7=>∑h:Fin 18,Z ((row,lab (.inr q.1)),(q.2,h)) • w (lab (.inr q.1),h)
 D.rank=74 ∧ finrank ℂ D.mulVecLin.ker=3 ∧
 finrank ℂ (span ℂ (range B))=70 ∧ finrank ℂ ((Fin 74→ℂ)⧸span ℂ (range B))=4 ∧
 ∀M:Fin 11→Fin 74→ℂ,(∀i,M i∈span ℂ (range (A i)))→(∑i,M i)=0→M≠0→
 span ℂ (range M)⊔span ℂ (range B)=⊤:=by
 classical
 let v:Fin 55→ℂ:=fun j=>((j.val+1:ℕ):ℂ)
 have vinj:Function.Injective v:=by
  intro i j h;apply Fin.ext;change ((i.val+1:ℕ):ℂ)=((j.val+1:ℕ):ℂ) at h
  exact Nat.add_right_cancel (by exact_mod_cast h:i.val+1=j.val+1)
 have vn(i:Fin 55):v i≠0:=by dsimp[v];exact_mod_cast (Nat.succ_ne_zero i.val)
 let root:(Unit⊕Fin 18)↪Fin 55:=(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp))
 let ord:Fin 74≃M2OwnerOut6592135 55 18:=Fintype.equivOfCardEq (by simp [M2OwnerOut6592135])
 obtain ⟨ω,pivot,w,same,live⟩:=u2_before_the_actual_unique_sender_relation_and_all_original_receiver_subsets_the_same_pivot_owns_a_truncated_full_spark_bank_spanning_each_true_owner_dec26
   (E:=74)(H:=18)(b:=55)(by decide)(by decide)(by decide) v vinj vn root ord
 let I:=Fin 30×((Fin 11⊕Fin 10)↪Fin 55)
 let J:=(Fin 30×Fin 55)×(Fin 7×Fin 18)
 let slot(i:I):((Fin 10×Fin 7)×Fin 18)↪J:={
  toFun:=fun q=>((i.1,i.2 (.inr q.1.1)),(q.1.2,q.2))
  inj':=by
   intro q q' eq
   apply Prod.ext
   · apply Prod.ext
     · exact Sum.inr.inj <| i.2.injective (congrArg (fun a:J=>a.1.2) eq)
     · exact congrArg (fun a:J=>a.2.1) eq
   · exact congrArg (fun a:J=>a.2.2) eq}
 have trueRank(l:(Fin 11⊕Fin 10)↪Fin 55):=
  u2_the_true_kernel_over_an_actual_before_marks_fullspark_sender_chart_has_the_unrounded_native_t_dimension_dec27
    (E:=74)(m:=10)(d:=7)(s:=4)(b:=55)(H:=18)(by decide)(by decide)(by decide)
    (⟨fun g=>l (.inl g),fun _ _ eq=>Sum.inl.inj (l.injective eq)⟩) w live
 obtain ⟨Z,valid⟩:=u2_one_global_mark_table_keeps_the_exact_original_receiver_quotient_dimension_and_full_complex_fourteen_for_every_local_label_pair_and_every_true_sender_dec27
   (I:=I)(J:=J)(b:=55)(E:=74)(m:=10)(d:=7)(H:=18)(u:=11)(t:=3)(s:=4)
   (by decide)(by decide)(by decide)(by decide)(by decide)(by decide) (fun i=>i.2) (fun _=>w) slot
   (fun _ n cap=>live n (by simpa only [Module.finrank_pi,Fintype.card_fin] using cap))
   (fun i=>(trueRank i.2).2)
 refine ⟨v,root,ord,ω,w,Z,vinj,vn,pivot,same,?_⟩
 intro row lab
 exact ⟨(trueRank lab).1,(trueRank lab).2,valid (row,lab)⟩
end
end RectangularH3.Gale
