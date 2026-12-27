import U2TheTrueNoPrivatePaper661BranchHasNoRemainingJointRankHypothesisAtAnyPostMarkSenderDec27WithSameRealR3AdditionalRowsDec27ExplicitMatrixR4
import U2OriginalSenderAndTrueKilledOwnerColumnsOfUnroundedTwelveOnExactlyTheSameComplexAmbientFamilyDec27ReusedFusedPhysicalParentsR5WithActualCanonicalPart4AndDetMapR6
namespace RectangularH3.Gale
open LinearMap Matrix Module Submodule Set IntermediateField
noncomputable section

/-- p=0 and arbitrary t. Use all m original owners of one additional row.
J is *computed from* the bad functional, and not an input. The shared z
is chosen independent only over the ORIGINAL K0, before the sender/ell.
The original complex (12) is used unchanged for the actual sender/chart;
no common annihilator across private rows and no hypothesized joint rank. -/
theorem u2_at_an_arbitrary_post_mark_native_sender_every_single_additional_owner_is_detected_on_one_unchanged_independent_table_from_the_actual_complex_twelve_dec27
    {K₀:Type}[Field K₀][Algebra K₀ ℂ]{E m d H t s:ℕ}
    (z:(Fin m×Fin d)×Fin H→ℂ) (hz:AlgebraicIndependent K₀ z)
    (S:Finset ℂ) (K:IntermediateField K₀ ℂ) (hk:K=adjoin K₀ (S:Set ℂ))
    (M:Fin (m+1)→Fin E→K) (w:Fin m→Fin H→Fin E→K)
    (ell:(Fin E→K)→ₗ[K]ℂ) (onM:∀i,ell (M i)=0)
    (marks:∀g l,∑h,ell (w g h)*z ((g,l),h)=0)
    (cost:S.card+1≤t) (sm:s≤m) (fit:t≤m-s+1)
    (true12:∀J:Finset (Fin m),min E (J.card*d+m)≤finrank ℂ ↑(J.sup (fun g=>span ℂ (Set.range (fun h e=>(w g h e:ℂ)))) ⊔ span ℂ (Set.range (fun i e=>(M i e:ℂ))))):ell=0:=by
  classical
  by_contra bad
  let J:Finset (Fin m):=Finset.univ.filter (fun g=>∀h,ell (w g h)=0)
  let X:=span K (Set.range M) ⊔ span K (Set.range (fun q:(↥J)×Fin H=>w q.1.val q.2))
  have onJ(g:Fin m) (mem:g∈J) (h:Fin H):ell (w g h)=0:=(Finset.mem_filter.mp mem).2 h
  have kill:X≤ell.ker:=by
    apply sup_le <;> apply span_le.mpr
    · rintro _ ⟨i,rfl⟩;exact onM i
    · rintro _ ⟨⟨g,h⟩,rfl⟩;exact onJ g.val g.property h
  have budget:=u2_the_original_complex_unrounded_twelve_on_a_physical_sender_and_its_killed_receiver_owners_consumes_the_actual_post_mark_matrix_without_any_rank_liftingassumption_dec27 M w J ell bad onM onJ (true12 J)
  let live:=Jᶜ
  let ix:(↥live×Fin d)×Fin H→(Fin m×Fin d)×Fin H:=fun q=>((q.1.1.val,q.1.2),q.2)
  have inj:Function.Injective ix:=by rintro ⟨⟨h,l⟩,y⟩ ⟨⟨h',l'⟩,y'⟩ eq;exact Prod.ext (Prod.ext (Subtype.ext (congrArg (fun q:(Fin m×Fin d)×Fin H=>q.1.1) eq)) (congrArg (fun q:(Fin m×Fin d)×Fin H=>q.1.2) eq)) (congrArg (fun q:(Fin m×Fin d)×Fin H=>q.2) eq)
  have sees(g:↥live):∃h,ell (w g.val h)≠0:=by
    by_contra! all
    exact (Finset.mem_compl.mp g.property) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,all⟩)
  exact bad (u2_the_no_private_paper_661_branch_in_the_real_original_mark_coordinates_has_no_bad_post_mark_dual_and_needs_no_joint_rank_hypothesis_dec27 (z∘ix) (hz.comp ix inj) S K hk X ell kill (fun g:↥live=>w g.val) sees (fun g l=>marks g.val l) (m:=m) (d:=d) (j:=J.card) (s:=s) (t:=t) (by simp [live,Finset.card_compl]) (Fintype.card_fin d) (by simpa using J.card_le_univ) sm cost fit budget)
end
end RectangularH3.Gale
