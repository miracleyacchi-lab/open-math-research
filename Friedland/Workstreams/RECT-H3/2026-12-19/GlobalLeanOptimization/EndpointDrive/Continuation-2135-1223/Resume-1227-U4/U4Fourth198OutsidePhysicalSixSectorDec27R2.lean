import U4OriginalWideSixPhysicalGridOnCanonicalRootDec27
namespace RectangularH3.Backwards107.YearEnd
/-- Original physical six-mark stock ceiling region, in the literal
unrounded native dimensions. This is removed only from the fourth input. -/
def ActualOriginalSixMarkWideSectorDec27 (a b c : ℕ) : Prop :=
  16≤a ∧ a≤b ∧ 0<c ∧ 3*b<deficit a b c ∧ 2*deficit a b c≤7*(b-6) ∧
    6*(a-1)≤(a-8)*((b-6)/4)

theorem original_fourth_port_entire_physical_six_mark_region_dec27 (P : Scope) :
  RootPortFourth198 (fun a b c=>P a b c ∧ ActualOriginalSixMarkWideSectorDec27 a b c) := by
  intro a b c _st guard _lo _hi _ha _no _hard
  obtain ⟨s,ab,cp,hd,upper,rows⟩:=guard.1.2
  exact RectangularH3.PaperPencil.the_entire_genuine_physical_six_owner_sector_gives_an_unconditional_grid_at_its_true_original_rank_without_any_old_aspect_cut_Dec26 s ab cp hd upper rows

theorem root_fourth_iff_exact_old_guards_outside_the_true_unconditional_six_mark_sector_dec27 (P : Scope) :
  RootPortFourth198 P ↔ RootPortFourth198 (fun a b c=>P a b c ∧ ¬ActualOriginalSixMarkWideSectorDec27 a b c) := by
  constructor
  · intro h a b c st guard
    exact h st ⟨guard.1.1,guard.2⟩
  · intro h a b c st guard lo hi ha no hard
    classical
    by_cases w : ActualOriginalSixMarkWideSectorDec27 a b c
    · rcases w with ⟨s,ab,cp,hd,upper,rows⟩
      exact RectangularH3.PaperPencil.the_entire_genuine_physical_six_owner_sector_gives_an_unconditional_grid_at_its_true_original_rank_without_any_old_aspect_cut_Dec26 s ab cp hd upper rows
    · exact h st ⟨⟨guard.1,w⟩,guard.2⟩ lo hi ha no hard
#check @original_fourth_port_entire_physical_six_mark_region_dec27
#print axioms original_fourth_port_entire_physical_six_mark_region_dec27
#check @root_fourth_iff_exact_old_guards_outside_the_true_unconditional_six_mark_sector_dec27
#print axioms root_fourth_iff_exact_old_guards_outside_the_true_unconditional_six_mark_sector_dec27
end RectangularH3.Backwards107.YearEnd
