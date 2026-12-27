import U2ForTheTruePostmarkFourteenAtEveryOriginalSenderTheOnlyRemainingTestIsLiteralFullRankOfTheSameOwnerPlanesRestrictedToEachDualHyperplaneContainingTheReceiverDec27RankTypeR2SupMemberR3
namespace RectangularH3.Gale
open LinearMap Module Submodule
open scoped BigOperators
noncomputable section
/-- The quotient dimension bound is the ACTUAL one (no nominal-dimension
replacement). If only one receiver coordinate is missing, testing a
projective pencil in arbitrarily many sender directions reduces to ONE
ordinary rank: clip every real sender polar by that same real receiver.
If the quotient is zero, every sender is automatically paid. -/
theorem u2_when_the_actual_receiver_cokernel_is_one_dimensional_one_original_owner_intersection_rank_and_no_projective_parameter_is_exactly_unrounded_fourteen_dec27
 {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype I]
 (U:I→Submodule K V)(D:Submodule K V)(one:finrank K (V⧸D)=1):
 let Z := Submodule.pi Set.univ U ⊓ (∑i:I, (LinearMap.proj i : (I→V) →ₗ[K] V)).ker
 (∀M:Z,M≠0→span K (Set.range M.val)⊔D=⊤) ↔
 ((∑i,finrank K (U i ⊓ D : Submodule K V))=finrank K (⨆i:I,(U i ⊓ D : Submodule K V) : Submodule K V)) := by
 classical
 intro Z
 have cost := D.finrank_quotient_add_finrank
 have ltD : D<⊤ := by
   apply lt_top_iff_ne_top.mpr
   intro e
   have dim : finrank K D = finrank K V := by rw [e,finrank_top]
   omega
 have same (l:V→ₗ[K]K) (nz:l≠0) (hD:D≤l.ker) : l.ker=D := by
   by_contra ne
   have h₁ := finrank_lt_finrank_of_lt (lt_of_le_of_ne hD (Ne.symm ne))
   have h₂ := l.ker.finrank_lt (fun e=>nz (LinearMap.ker_eq_top.mp e))
   omega
 constructor
 · intro paid
   obtain ⟨l,nz,hD⟩:=D.exists_le_ker_of_lt_top ltD
   have test := (u2_actual_projective_fourteen_is_exactly_the_sum_rank_test_of_its_real_owner_hyperplane_sections_in_the_receiver_annihilator_dec27 U D).mp paid l nz hD
   simpa only [same l nz hD] using test
 · intro test
   apply (u2_actual_projective_fourteen_is_exactly_the_sum_rank_test_of_its_real_owner_hyperplane_sections_in_the_receiver_annihilator_dec27 U D).mpr
   intro l nz hD
   simpa only [same l nz hD] using test

theorem u2_if_the_actual_receiver_has_no_missing_row_then_every_sender_at_that_original_marking_pays_its_true_unrounded_fourteen_without_any_rank_or_section_parameters_dec27
 {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
 (D:Submodule K V)(empty:finrank K (V⧸D)=0)(M:I→V):span K (Set.range M)⊔D=⊤ := by
 have d:=D.finrank_quotient_add_finrank
 have h:D=⊤:=by
   by_contra ne
   have smaller:=D.finrank_lt ne
   omega
 rw [h,sup_top_eq]
end
end RectangularH3.Gale
