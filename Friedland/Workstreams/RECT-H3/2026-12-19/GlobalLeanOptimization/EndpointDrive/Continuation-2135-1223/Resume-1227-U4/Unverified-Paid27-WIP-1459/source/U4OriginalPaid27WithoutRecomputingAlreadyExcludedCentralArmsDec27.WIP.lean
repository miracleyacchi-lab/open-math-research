import U4OriginalInitialFourWholeGridDec27
import U4MiddleTwoOriginalWholeGridDec27
import U4OriginalNarrowWholeFrameGridDec27
import U4FourthExactOutsideOriginalComplete16PeakAndDualDec27

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Backwards107.YearEnd
/-- The original paid27 middle two-owner conditions, unchanged. -/
def OriginalPaid27MiddleTwoDec27 (a b c : ℕ) : Prop :=
  2*a≤b ∧ b<4*a ∧ 100≤b ∧ L a b+14≤c ∧ (3*a≤b ∨ L a b+20≤c) ∧
  2*(expected a b c/a)-b<14 ∧ c-L a b≤2*(expected a b c/a)-b+32

/-- The entire low/middle remainder of old V24 paid27. The central 16x
branch is already removed by the verified exact original fourth shape. -/
def OriginalRemainingPaid27Dec27 (a b c:ℕ) : Prop :=
 OriginalInitialFourActualPaidScopeDec27 a b c ∨
 V24Central.lowNarrow a b c ∨ OriginalPaid27MiddleTwoDec27 a b c

theorem all_original_remaining_paid27_grid_dec27 {a b c:ℕ} (s:Strict a b c)
 (ha:25≤a) (lo:L a b+5≤c) (hit:OriginalRemainingPaid27Dec27 a b c) :
 GridSpan a b c (expected a b c) := by
 rcases hit with h|h|⟨w,u,bw,l,z,sm,k⟩
 · exact original_initial_four_actual_paid_is_valid_dec27 s h
 · exact V24Central.lowNarrowGrid ha lo h
 exact V24Central.short2 ha w u bw l z sm k

theorem fourth_at_every_actual_scope_outside_all_three_remaining_original_paid27_charts_dec27 (P:Scope) :
 RootPortFourth198 P ↔
 RootPortFourth198 (fun a b c=>P a b c ∧ ¬OriginalRemainingPaid27Dec27 a b c) := by
 constructor
 · intro h a b c s t
   exact h s ⟨t.1.1,t.2⟩
 · intro h a b c s t lo hi ha no hard
   classical
   by_cases pay:OriginalRemainingPaid27Dec27 a b c
   · exact all_original_remaining_paid27_grid_dec27 s (by omega) lo pay
   · exact h s ⟨⟨t.1,pay⟩,t.2⟩ lo hi ha no hard

/-- Old Consume.rest and paperLeft implications are redundant after the
adopted fourth shape and the actual first-four chart. In particular
nothing must be assumed about the old twoAt/fourAt discriminator to
remove those vacuous side branches. -/
theorem original_paid27_and_adopted_shape_imply_the_old_width_guards_dec27
 {a b c:ℕ} (ha:48≤a) (lo:L a b+5≤c)
 (shape:FourthOriginal16PeakResidualShapeDec27 a b c)
 (no:¬OriginalRemainingPaid27Dec27 a b c) :
 b<4*a^2 ∧ (b<48*a ∨ c<L a b+11 ∨ 2*L a b≤c+5) ∧
 (4*a≤b → L a b+28≤c ∧ 14≤2*(expected a b c/a)-b) ∧
 ¬(16*a≤b ∧ c≤L a b+27) ∧ ¬(48*a≤b ∧ c+6≤2*L a b) := by
 obtain ⟨sq,h16,peak⟩:=shape
 have neverFirst:¬OriginalInitialFourActualPaidScopeDec27 a b c :=
    fun h=>no (.inl h)
 unfold OriginalInitialFourActualPaidScopeDec27 at neverFirst
 have w4:4*a≤b → L a b+28≤c ∧ 14≤2*(expected a b c/a)-b:=by
   intro w
   exact ⟨by omega,by omega⟩
 refine ⟨by omega,?_,w4,?_,?_⟩
 · by_cases w:b<48*a
   · exact .inl w
   exact .inr (.inr (h16 (by omega)))
 · intro ⟨w,k⟩
   have noc := (w4 (by omega)).1
   omega
 · intro ⟨w,k⟩
   have h := h16 (by omega)
   omega

#check @all_original_remaining_paid27_grid_dec27
#print axioms all_original_remaining_paid27_grid_dec27
#check @fourth_at_every_actual_scope_outside_all_three_remaining_original_paid27_charts_dec27
#print axioms fourth_at_every_actual_scope_outside_all_three_remaining_original_paid27_charts_dec27
#check @original_paid27_and_adopted_shape_imply_the_old_width_guards_dec27
#print axioms original_paid27_and_adopted_shape_imply_the_old_width_guards_dec27
end RectangularH3.Backwards107.YearEnd
