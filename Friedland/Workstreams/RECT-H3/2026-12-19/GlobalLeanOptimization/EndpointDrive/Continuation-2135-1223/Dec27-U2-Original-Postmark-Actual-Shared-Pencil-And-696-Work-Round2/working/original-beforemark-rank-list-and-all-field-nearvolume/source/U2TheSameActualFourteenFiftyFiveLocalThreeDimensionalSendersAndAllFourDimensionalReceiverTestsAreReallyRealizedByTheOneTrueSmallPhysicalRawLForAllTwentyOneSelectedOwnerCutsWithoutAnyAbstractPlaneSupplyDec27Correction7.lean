import U2Actual14x55SmallNativeChartOneMarkForAllThirtyTrueFourDimensionalReceiverQuotientsEveryPostmarkThreeDimensionalSenderAndEveryOriginalLabellingDec27Correction7
import U2EveryActualLocalUnroundedSenderAndReceiverPlaneFromOneOriginalSmallOwnerPivotIsCutOutByOneCommonRawLFamilyExactlyOnItsActualCoefficientsWithoutReprovingRadoOrSpectralRegularityDec27R2
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
namespace RectangularH3.Gale
open MvPolynomial Matrix Submodule Module LinearMap Set
open scoped BigOperators Classical
noncomputable section
/-- The unrounded (14,55,630;696) zero-private example. At ONE true
precut data set and one receiver mark table, after choosing a local
11+10 labelling, a SINGLE raw L cuts out the very same 21 native
7-planes, with the previous all-postmark (14) and four-dimensional
quotient. No separately supplied owner plane, cut rank, or surrogate
Gale matrix. This is still before the spectral open and the transport
to the actual 696 pairs. -/
theorem u2_on_the_genuine_fourteen_fiftyfive_three_sender_four_receiver_quotient_chart_every_real_selected_physical_column_is_cut_out_by_just_one_raw_L_and_every_real_postmark_relation_keeps_its_actual_fourteen_dec27 :
 ∃(v:Fin 55→ℂ)(root:(Unit⊕Fin 18)↪Fin 55)(ord:Fin 74≃M2OwnerOut6592135 55 18)
   (ω:M2OwnerVars6592135 55 18→ℂ)(w:Fin 55×Fin 18→Fin 74→ℂ)
   (Z:((Fin 30×Fin 55)×(Fin 7×Fin 18))→ℂ),
 IsUnit (((u2SmallActualFM1357.map (eval ω)).submatrix root id).det) ∧
 ∀(y:Fin 30)(lab:(Fin 11⊕Fin 10)↪Fin 55),
 let send:=fun (i:Fin 11)(j:Fin 7)=>w (lab (.inl i),Fin.castLEEmb (by decide:7≤18) j)
 let recv:=fun (i:Fin 10)(j:Fin 7)=>∑h:Fin 18,Z ((y,lab (.inr i)),(j,h)) • w (lab (.inr i),h)
 let K:=fun i:Fin 11⊕Fin 10=>span ℂ (range (Sum.elim send recv i))
 let D:=span ℂ (range (fun q:Fin 10×Fin 7=>recv q.1 q.2))
 let C:=fun (i:Fin 11⊕Fin 10)=>Matrix.of fun (j:Fin 74)(l:Fin 18)=>eval ω (m2PhysOwnerGen6592135 v (lab i) l (ord j))
 let F:=fun (i:Fin 11⊕Fin 10)=>Matrix.of fun (j:Fin 55)(l:Fin 18)=>ω (.inr (j,l))-ω (.inr (lab i,l))
 (∀i,finrank ℂ (K i)=7) ∧
 (∃z:U2CutRaw1314 54 11 0→ℂ,∀i (x:Fin 18→ℂ),(C i)*ᵥx∈K i ↔
   ∀l:Fin 11,∑j:Fin 55,((Pi.single (0:Fin 55) (1:ℂ)) j+eval z (u2RawCutVector1314 (.inl l) (lab i) j))*((F i)*ᵥx) j=0) ∧
 finrank ℂ ((Fin 74→ℂ)⧸D)=4 ∧
 ∀M:Fin 11→Fin 74→ℂ,(∀i,M i∈K (.inl i))→(∑i,M i)=0→M≠0→span ℂ (range M)⊔D=⊤:=by
 classical
 obtain ⟨v,root,ord,ω,w,Z,_vinj,_vn,pivot,same,success⟩:=
  u2_on_the_original_fourteen_fiftyfive_chart_all_thirty_receiver_quotients_have_exact_dimension_four_and_all_true_three_dimensional_senders_surject_onto_each_with_the_same_cut_table_dec27
 refine ⟨v,root,ord,ω,w,Z,pivot,?_⟩
 intro y lab send recv K D C F
 let W(j:Fin 55):=span ℂ (range fun h:Fin 18=>w (j,h))
 have spanW(i):W (lab i)=LinearMap.range (C i).mulVecLin:=by rw [Matrix.range_mulVecLin];exact same _
 have dimW(i):finrank ℂ (W (lab i))=18:=by
  rw [spanW]
  have both:=u2_native_owner_graph_and_its_literal_R_are_both_injective1409 v ω (lab i) root pivot
  have inj:Function.Injective (C i).mulVec:=by
   intro x x' e;apply both.1;funext j
   simpa only [C,Matrix.mulVec,dotProduct,Matrix.of_apply,ord.apply_symm_apply] using congrFun e (ord.symm j)
  simpa using LinearMap.finrank_range_of_inj inj
 have sub(i):K i≤W (lab i):=by
  apply span_le.mpr;rintro _ ⟨j,rfl⟩
  cases i with
  | inl i=>exact subset_span ⟨_,rfl⟩
  | inr i=>
   change (∑h:Fin 18,_ • w (lab (.inr i),h))∈W (lab (.inr i))
   exact Submodule.sum_mem _ fun h _=>Submodule.smul_mem _ _ (subset_span ⟨_,rfl⟩)
 have indB:LinearIndependent ℂ (fun q:Fin 10×Fin 7=>recv q.1 q.2):=
  linearIndependent_iff_card_eq_finrank_span.mpr (by
    simpa only [Fintype.card_prod,Fintype.card_fin] using (success y lab).2.2.1.symm)
 have dim(i):finrank ℂ (K i)=7:=by
  apply Eq.trans (finrank_span_eq_card (R:=ℂ) (b:=Sum.elim send recv i) ?_) (Fintype.card_fin _)
  cases i with
  | inl i=>
   have ind:LinearIndependent ℂ (fun h:Fin 18=>w (lab (.inl i),h)):=
    linearIndependent_iff_card_eq_finrank_span.mpr (by simpa only [Fintype.card_fin] using (dimW (.inl i)).symm)
   exact ind.comp _ (Fin.castLEEmb (by decide:7≤18)).injective
  | inr i=>exact indB.comp (fun j=>(i,j)) (fun _ _ h=>congrArg Prod.snd h)
 let ord21:(Fin 11⊕Fin 10)≃Fin 21:=finSumFinEquiv
 let e:Fin 21↪Fin 55:=ord21.symm.toEmbedding.trans lab
 let g:Fin 55→ℂ:=Pi.single (0:Fin 55) 1
 obtain ⟨z,read⟩:=u2_the_exact_same_raw_anchored_L_array_cuts_out_every_actual_local_sender_and_additional_receiver_d_plane_at_the_original_small_owner_pivot_dec27
  (B:=54)(H:=18)(d:=7)(u:=11)(by decide) e v ω root ord pivot g (by simp [g,Pi.single_apply])
  (fun j=>K (ord21.symm j)) (fun i=>(sub _).trans (spanW _).le) (fun i=>dim _)
 refine ⟨dim,⟨z,fun i x=>?_⟩,(success y lab).2.2.2.1,?_⟩
 · simpa only [e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,
   g,C,F,Matrix.submatrix_apply,id_eq,Matrix.of_apply] using read (ord21 i) x
 · exact (success y lab).2.2.2.2
end
end RectangularH3.Gale
