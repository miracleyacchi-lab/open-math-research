import U5LowFourOwnerAllWidths100InTheActualInitialOffsetsDec27
import U5UnconditionalLowFourOwnerPhysicalBudgetsFromTheActualFrameDec27
namespace RectangularH3.V24Central
open RectangularH3.Backwards107
theorem one_real_frame_and_all_its_actual_outside_placements_for_the_initial_width100_dec27
  {a b c : ℕ} (ha:13≤a) (ua:a≤24) (hb:100≤b) (lo:L a b+5≤c) (up:c≤L a b+12) :
  ∃ F : Frame738 a b c, ∀ g : Fin a, F.PhysicalZ g := by
 have covered := lowUniform28 ha ua hb lo up
 obtain ⟨F⟩ := frame738Low28 covered
 exact ⟨F,fun g=>F.physicalZLow28 covered g⟩
#print axioms one_real_frame_and_all_its_actual_outside_placements_for_the_initial_width100_dec27
end RectangularH3.V24Central
