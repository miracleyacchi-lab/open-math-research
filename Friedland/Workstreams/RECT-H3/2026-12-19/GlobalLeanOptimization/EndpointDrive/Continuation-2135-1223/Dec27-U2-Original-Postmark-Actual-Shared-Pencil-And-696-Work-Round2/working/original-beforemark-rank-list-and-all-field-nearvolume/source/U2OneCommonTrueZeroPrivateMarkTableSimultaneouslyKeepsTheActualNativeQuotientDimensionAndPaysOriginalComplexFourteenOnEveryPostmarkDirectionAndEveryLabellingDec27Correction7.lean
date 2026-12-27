import U2EveryPhysicalNoPrivateGaleRowUsesTheTrueOriginalTwelveBeforeAllSubsequentSenderAndFunctionalChoicesDec27WithSameRealR3AdditionalRowsDec27Correction7
import U2OneGenuineSenderKernelChartAndOriginalIndependentReceiverCutTableWithItsFullSeparatePrivateRanksDec27R2
import U2OneTruePostMarkSenderInItsOriginalFixedTDimensionalKernelCostsTMinusOnePlusOnlyTheActivePrivateSlotsDec27CorrectFieldAndLiteralFiniteImageCardR3
import U2OneActualComplexReceiverPickingAllItsFiniteCoordinatesSimultaneouslyOverTheExactFiniteOriginalMarkedDataUsesOnlyTranscendenceBasisAndElementaryPolynomialRootsDec26
import U2ARealComplexReceiverDualIsZeroWhenItsActualPostMarkSenderFieldRestrictionVanishesOnEveryLiteralCoordinateDec27
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace RectangularH3.Gale
open Module LinearMap Matrix Set Submodule IntermediateField
open scoped BigOperators
noncomputable section
/-- Auxiliary: the same finite ground field contains the physical bank and
its genuine preselected sender kernel frame. z is allowed to be *any*
subtable of the one global mark table chosen later. -/
private theorem original_fourteen_from_one_global_mark_and_an_already_frozen_local_kernel
 {K₀:IntermediateField ℚ ℂ}{b E m d H u t s:ℕ}(hu:H=d+u)(dp:2≤d)(up:2≤u)(mass:E=m*d+s)(fill:s≤m)(fit:t≤m-s+1)
 (lab:(Fin (m+1)⊕Fin m)↪Fin b)(w:Fin b×Fin H→Fin E→ℂ)
 (live:∀n,n≤finrank ℂ (Fin E→ℂ)→∀p:Fin n↪Fin b×Fin H,LinearIndependent ℂ (w∘p))
 (bank:Fin t→Fin (m+1)→Fin E→ℂ)(wf:∀q e,w q e∈K₀)(bf:∀j i e,bank j i e∈K₀)
 (z:(Fin m×Fin d)×Fin H→ℂ)(hz:AlgebraicIndependent K₀ z):
 let A:=fun (i:Fin (m+1))(j:Fin d)=>w (lab (.inl i),Fin.castLEEmb (show d≤H by omega) j)
 (∀M:Fin (m+1)→Fin E→ℂ,(∀i,M i∈span ℂ (range (A i)))→(∑i,M i)=0→M≠0→
    ∃x:Fin t→ℂ,x≠0 ∧ ∀i e,M i e=∑k,x k*bank k i e)→
 let Z:=fun (q:Fin m×Fin d)=>∑h:Fin H,z (q,h) • w (lab (.inr q.1),h)
 ∀M:Fin (m+1)→Fin E→ℂ,(∀i,M i∈span ℂ (range (A i)))→(∑i,M i)=0→M≠0→
 span ℂ (range M) ⊔ span ℂ (range Z)=⊤:=by
 classical
 intro A fromTrue Z M bel relation nonzero
 let sender(j:Fin t)(i:Fin (m+1)×Fin E):K₀:=⟨bank j i.1 i.2,bf _ _ _⟩
 obtain ⟨x,xnz,components⟩:=fromTrue M bel relation nonzero
 obtain ⟨α,ok,S,cost0,over,_⟩:=u2_one_sender_in_its_actual_fixed_kernel_chart_and_all_its_genuine_private_slots_are_over_at_most_t_minus_one_plus_the_active_slot_count_dec27
   sender x xnz (fun q:Fin 0=>Fin.elim0 q) ∅ (fun q=>Fin.elim0 q)
 let K:=adjoin K₀ (S:Set ℂ)
 have cost:S.card+1≤t:=by simpa using cost0
 have norm(i)(e):M i e/α∈K:=by rw[components];exact over (i,e)
 let M₀(i:Fin (m+1))(e:Fin E):K:=⟨M i e/α,norm i e⟩
 let W₀(q:Fin b×Fin H)(e:Fin E):K:=
  ⟨w q e,show (w q e:ℂ)∈K from K.algebraMap_mem (⟨w q e,wf q e⟩:K₀)⟩
 have ident(i:Fin (m+1)):(fun e:Fin E=>(M₀ i e:ℂ))=α⁻¹ • M i:=by
  funext e;change M i e / α=α⁻¹*M i e;rw[div_eq_inv_mul]
 by_contra bad
 let X:=span ℂ (range M)⊔span ℂ (range Z)
 obtain ⟨φ,positive,killed⟩:=X.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr bad)
 have killsM(i):φ (M i)=0:=killed (le_sup_left (subset_span ⟨i,rfl⟩))
 have killsZ(q):φ (Z q)=0:=killed (le_sup_right (subset_span ⟨q,rfl⟩))
 let restrict:(Fin E→K)→ₗ[K]ℂ:={
  toFun:=fun v=>φ fun e=>(v e:ℂ)
  map_add':=fun x y=>φ.map_add (fun e=>(x e:ℂ)) (fun e=>(y e:ℂ))
  map_smul':=fun z x=>φ.map_smul (z:ℂ) (fun e=>(x e:ℂ))}
 have vanish:=u2_the_actual_postmark_no_private_equations_have_no_nonzero_additional_functional_on_either_original_fullspark_owner_chart_dec27 hu dp up mass fill fit z hz S K rfl cost lab W₀ M₀ restrict
   (fun i=>by change φ (fun e=>(M₀ i e:ℂ))=0;rw[ident,map_smul,killsM,smul_zero])
   (fun g l=>by
    have eq:=killsZ (g,l)
    change φ (∑h:Fin H,z ((g,l),h) • w (lab (.inr g),h))=0 at eq
    simpa [restrict,W₀,map_sum,map_smul,smul_eq_mul,mul_comm] using eq)
   live
   (fun i=>by rw[ident];exact (span ℂ (range (A i))).smul_mem _ (bel i))
   (by simp_rw[ident];rw[←Finset.smul_sum,relation,smul_zero])
   (by intro zed;apply nonzero;funext i
       have v:=congrFun zed i
       rw[ident] at v
       simpa only [Pi.zero_apply,smul_eq_zero,inv_eq_zero,ok,false_or] using v)
 apply positive
 apply u2_the_real_ambient_receiver_dual_on_a_full_quotient_coordinate_array_is_zero_if_its_restriction_to_the_sender_field_coordinate_array_is_zero_dec27 K φ
 intro v
 exact congrArg (fun f:(Fin E→K)→ₗ[K]ℂ=>f v) vanish

/-- One original mark table works before ALL the finitely many sender–receiver
pairs, all normalized directions and every actual receiver dual. No disjointness
is demanded between distinct pairs' coordinate maps: the *same* global coordinate
may occur across different profiles; only each one physical row uses independent slots.
This is a local full-spark chart result, not yet generic transfer to all original r pairs. -/
theorem u2_one_global_mark_table_keeps_the_exact_original_receiver_quotient_dimension_and_full_complex_fourteen_for_every_local_label_pair_and_every_true_sender_dec27
 {I J:Type}[Fintype I][Fintype J]{b E m d H u t s:ℕ}
 (hu:H=d+u)(dp:2≤d)(up:2≤u)(mass:E=m*d+s)(fill:s≤m)(fit:t≤m-s+1)
 (lab:I→((Fin (m+1)⊕Fin m)↪Fin b))(w:I→Fin b×Fin H→Fin E→ℂ)
 (slot:I→(((Fin m×Fin d)×Fin H)↪J))
 (live:∀i n,n≤finrank ℂ (Fin E→ℂ)→∀p:Fin n↪Fin b×Fin H,LinearIndependent ℂ (w i∘p)):
 let A:=fun i (g:Fin (m+1))(l:Fin d)=>w i (lab i (.inl g),Fin.castLEEmb (show d≤H by omega) l)
 let D:I→Matrix (Fin E) (Fin (m+1)×Fin d) ℂ:=fun i e q=>A i q.1 q.2 e
 (∀i,finrank ℂ (D i).mulVecLin.ker=t) →
 ∃Z:J→ℂ,∀i,
 let B:=fun (q:Fin m×Fin d)=>∑h:Fin H,Z (slot i (q,h)) • w i (lab i (.inr q.1),h)
 finrank ℂ (span ℂ (range B))=m*d ∧ finrank ℂ ((Fin E→ℂ)⧸span ℂ (range B))=s ∧
 ∀M:Fin (m+1)→Fin E→ℂ,(∀g,M g∈span ℂ (range (A i g)))→(∑g,M g)=0→M≠0→
 span ℂ (range M) ⊔ span ℂ (range B)=⊤:=by
 classical
 intro A D rank
 choose bank possible using fun i=>u2_one_basis_of_the_genuine_physical_sender_slot_kernel_fixed_before_all_receivers_parametrises_every_postmark_original_sender_component_relation_dec27 (A i) (rank i)
 let ix:=(I×((Fin t×Fin (m+1))×Fin E))⊕(I×((Fin b×Fin H)×Fin E))
 let origVal:ix→ℂ:=Sum.elim (fun q=>bank q.1 q.2.1.1 q.2.1.2 q.2.2) (fun q=>w q.1 q.2.1 q.2.2)
 let orig:=Finset.univ.image origVal
 let K₀:=adjoin ℚ (orig:Set ℂ)
 have fixed(q:ix):origVal q∈K₀:=IntermediateField.subset_adjoin ℚ _ (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩)
 obtain ⟨z,hz⟩:=RectangularH3.Backwards107.YearEnd.u2_at_the_same_fixed_actual_finite_complex_marked_data_arbitrarily_many_receiver_coordinates_can_be_selected_simultaneously_algebraically_independent_dec26 orig (Fintype.card J)
 let e:=Fintype.equivFin J
 let Z:=z∘e
 have good:AlgebraicIndependent K₀ Z:=hz.comp e e.injective
 refine ⟨Z,?_⟩
 intro i B
 have dh:d≤H:=by omega
 let wf(g:Fin m)(y:Fin H)(e:Fin E):K₀:=⟨w i (lab i (.inr g),y) e,fixed (.inr (i,(lab i (.inr g),y),e))⟩
 let A0:Matrix (Fin E) (Fin m×Fin d) ℂ:=fun e q=>w i (lab i (.inr q.1),Fin.castLEEmb dh q.2) e
 let B0:Matrix (Fin E) (Fin m×Fin d) ℂ:=fun e q=>B q e
 have comp:A0.rank≤B0.rank:=by
   have x:=u2_the_true_original_marked_receiver_columns_simultaneously_keep_at_least_the_rank_of_all_the_first_d_distinct_native_cuts_on_the_same_preselected_table_dec27 dh (slot i) wf Z good
   let B1:Matrix (Fin E) (Fin m×Fin d) ℂ:=fun e q=>∑h:Fin H,Z (slot i (q,h))*(w i (lab i (.inr q.1),h) e)
   change A0.rank≤B1.rank at x
   have same:B0=B1:=by
    ext e q
    change (∑h:Fin H,Z (slot i (q,h)) • w i (lab i (.inr q.1),h)) e=_
    simp only [B1,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw[same];exact x
 let embed:Fin m×Fin d↪Fin b×Fin H:=⟨fun p=>(lab i (.inr p.1),Fin.castLEEmb dh p.2),by
   intro p q eq;exact Prod.ext (Sum.inr.inj ((lab i).injective (congrArg Prod.fst eq))) ((Fin.castLEEmb dh).injective (congrArg Prod.snd eq))⟩
 have ind:=u2_arbitrary_finite_joint_subroster_of_a_true_flat_full_spark_physical_bank_is_independent_up_to_its_actual_capacity_dec26 (w i) (live i) embed
  (by simpa only [Module.finrank_pi,Fintype.card_fin,Fintype.card_prod] using (show m*d≤E by omega))
 have original:A0.rank=m*d:=by
   rw [Matrix.rank_eq_finrank_span_cols]
   simpa only [Fintype.card_prod,Fintype.card_fin] using finrank_span_eq_card ind
 have rB:finrank ℂ (span ℂ (range B))=m*d:=by
   rw [original,Matrix.rank_eq_finrank_span_cols] at comp
   exact le_antisymm (by simpa only [Fintype.card_prod,Fintype.card_fin] using (finrank_range_le_card (R:=ℂ) B)) comp
 have hQ:finrank ℂ ((Fin E→ℂ)⧸span ℂ (range B))=s:=by
   have eq:=(span ℂ (range B)).finrank_quotient_add_finrank
   rw [rB,Module.finrank_pi,Fintype.card_fin] at eq
   omega
 refine ⟨rB,hQ,?_⟩
 exact original_fourteen_from_one_global_mark_and_an_already_frozen_local_kernel hu dp up mass fill fit (lab i) (w i) (live i) (bank i)
   (fun q k=>fixed (.inr (i,q,k))) (fun g j k=>fixed (.inl (i,(g,j),k)))
   (Z∘slot i) (good.comp _ (slot i).injective) (possible i)
end
end RectangularH3.Gale
