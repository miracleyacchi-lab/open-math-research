import U2OnTheActualRankManyMarkedPairsTheSameOneSidedPhysicalReadOfEachPolarIsAutomaticallyTheExactFullAmbientEquivalenceIfTheTruePaidPostcutPlanesSpanTheNominalDeficitDec27
namespace RectangularH3.Gale
open RawArbitraryFieldDimensionDec26 LinearMap Module Submodule
open scoped BigOperators
noncomputable section
/-- A single genuine nonzero relation in the selected sender + the actual
(14) for a particular selected receiver suffice for the separate span hypothesis
of the ambient equivalence. There is no restriction that the sender has only
two nonzero components or that its direction be a constant vector. -/
theorem u2_the_true_postcut_sender_and_receiver_planes_span_the_entire_original_deficit_as_soon_as_one_ordinary_nonzero_sender_obeys_its_genuine_fourteen_dec27
 {K V I J:Type*}[Field K][AddCommGroup V][Module K V]
 (W:I⊕J→Submodule K V)(z:I→V)(mem:∀i,z i∈W (.inl i))
 (joint:span K (Set.range z)⊔(⨆j:J,W (.inr j))=⊤): (⨆i:I⊕J,W i)=⊤:=by
 apply top_unique
 rw[←joint]
 apply sup_le
 · apply Submodule.span_le.mpr
   rintro q ⟨i,rfl⟩
   exact (le_iSup W (.inl i)) (mem i)
 · apply iSup_le;intro j;exact le_iSup W (.inr j)
theorem u2_the_real_source_read_of_one_actual_p_zero_mixed_group_is_an_exact_ambient_equivalence_without_an_extra_span_dimension_or_reverse_lift_assumption_dec27
 {K V I J:Type*}[Field K][AddCommGroup V][Module K V][FiniteDimensional K V][Nonempty I]
 {a b r E d:ℕ}(a2:2≤a)(b2:2≤b)(size:r+E=a*b)(dif:E=d+(a+b-2))(dimV:finrank K V=E)
 (x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(lab:I⊕J→Fin r)(read:Bank K a b→ₗ[K]V)
 (W:I⊕J→Submodule K V)(wd:∀i,finrank K (W i)=d)
 (maps:∀i,∀F∈both x y (lab i),read F∈W i)
 (each:∀i,∀F∈both x y (lab i),read F=0→F=0)
 (z:I→V)(mem:∀i,z i∈W (.inl i))
 (joint:span K (Set.range z)⊔(⨆j:J,W (.inr j))=⊤):
 finrank K (full x y)=E ∧
 ∃iso:(full x y)≃ₗ[K]V,(∀F,iso F=read F.val) ∧
 ∀i,((both x y (lab i)).comap (full x y).subtype).map iso.toLinearMap=W i:=
 u2_the_same_forward_read_on_the_actual_source_polar_of_each_selected_mark_recovers_the_whole_unaugmented_nodal_kernel_and_the_exact_individual_postcut_planes_without_a_reverse_constructor_dec27
  a2 b2 size dif dimV x y lab read W wd (u2_the_true_postcut_sender_and_receiver_planes_span_the_entire_original_deficit_as_soon_as_one_ordinary_nonzero_sender_obeys_its_genuine_fourteen_dec27 W z mem joint) maps each
end
end RectangularH3.Gale
