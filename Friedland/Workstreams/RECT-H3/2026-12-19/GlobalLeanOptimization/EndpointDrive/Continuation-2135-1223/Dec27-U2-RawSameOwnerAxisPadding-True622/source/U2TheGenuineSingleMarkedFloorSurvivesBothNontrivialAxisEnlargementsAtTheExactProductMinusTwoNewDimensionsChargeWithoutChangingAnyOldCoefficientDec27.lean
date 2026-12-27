import U2AnyOriginalRawGaleBankCanAddAnEntireNewPhysicalAxisWithExactlyOneFewerNewMarkPerCoordinateWhenEachActualOwnerSeesOneCommonNonzeroPivotDec27
namespace RectangularH3.Gale.TrueOneShortAxisEnlargementDec27
open scoped BigOperators
variable {A B R S J U V F:Type*}
noncomputable section
/-- The two different extensions use distinguishable actual pairs and keep
the original marked owners in the left-left summand of the final mark set.
In particular cross-rectangle cells from new A and new B are not omitted. -/
abbrev EnlargedBothMarks (A B R U V:Type*) (a₀:A)(b₀:B):=
 EnlargedMarks (A⊕U) (EnlargedMarks B R U b₀) V (.inl a₀)
def bothPaddedX [Zero F][One F][DecidableEq A][DecidableEq U](a₀:A)(b₀:B)(x:R→A→F):
 EnlargedBothMarks A B R U V a₀ b₀→(A⊕U)→F:=
 paddedX (.inl a₀) (paddedY b₀ x)
def bothPaddedY [Zero F][One F][DecidableEq B][DecidableEq V](a₀:A)(b₀:B)(y:R→B→F):
 EnlargedBothMarks A B R U V a₀ b₀→(B⊕V)→F:=
 paddedY (.inl a₀) (paddedX b₀ y)
theorem adjoining_both_families_of_physical_coordinates_keeps_the_original_Gale_map_and_every_selected_owner_on_the_true_left_left_copy_using_only_its_two_nonzero_true_pivots_dec27
 [Field F][Fintype A][Fintype B][Fintype U][Fintype V][Fintype S]
 [DecidableEq A][DecidableEq B][DecidableEq U][DecidableEq V]
 (a₀:A)(b₀:B)(e:S→R)(G:J→S→F)(x:R→A→F)(y:R→B→F)
 (nx:∀s,x (e s) a₀≠0)(ny:∀s,y (e s) b₀≠0)(raw:RawFieldDirect2135 e G x y):
 RawFieldDirect2135 (fun s=>.inl (.inl (e s)):S→EnlargedBothMarks A B R U V a₀ b₀) G
  (bothPaddedX a₀ b₀ x) (bothPaddedY a₀ b₀ y):=by
 let emb:S→EnlargedMarks B R U b₀:=fun s=>.inl (e s)
 let X₁:EnlargedMarks B R U b₀→(A⊕U)→F:=paddedY b₀ x
 let Y₁:EnlargedMarks B R U b₀→B→F:=paddedX b₀ y
 have base:=transposing_both_native_axes_preserves_the_original_same_Gale_bank_dec27 e G x y raw
 have flip:RawFieldDirect2135 emb G Y₁ X₁:=
  one_fewer_new_standard_mark_per_added_row_preserves_the_unchanged_original_raw_Gale_equation_on_every_old_selected_owner_whose_first_pivot_is_nonzero_dec27 b₀ e G y x ny base
 have extA:RawFieldDirect2135 emb G X₁ Y₁:=transposing_both_native_axes_preserves_the_original_same_Gale_bank_dec27 emb G Y₁ X₁ flip
 have pivot(s:S):X₁ (emb s) (.inl a₀)≠0:=nx s
 exact one_fewer_new_standard_mark_per_added_row_preserves_the_unchanged_original_raw_Gale_equation_on_every_old_selected_owner_whose_first_pivot_is_nonzero_dec27 (.inl a₀) emb G X₁ Y₁ pivot extA
theorem the_two_axis_padding_preserves_the_exact_rank_charge_including_every_new_corner_cell_but_not_the_two_uncharged_original_pivots_dec27
 [Fintype A][Fintype B][Fintype R][Fintype U][Fintype V]
 [DecidableEq A][DecidableEq B][DecidableEq U](a₀:A)(b₀:B):
 Fintype.card (EnlargedBothMarks A B R U V a₀ b₀)=Fintype.card R+
  Fintype.card U*(Fintype.card B-1)+Fintype.card V*(Fintype.card A+Fintype.card U-1):=by
 rw [EnlargedBothMarks,
  the_required_new_mark_count_for_any_number_of_added_physical_coordinates_is_exactly_the_cardinality_of_the_omitted_pivot_complement_times_the_number_of_new_coordinates_dec27,
  the_required_new_mark_count_for_any_number_of_added_physical_coordinates_is_exactly_the_cardinality_of_the_omitted_pivot_complement_times_the_number_of_new_coordinates_dec27,
  Fintype.card_sum]
end
end RectangularH3.Gale.TrueOneShortAxisEnlargementDec27
