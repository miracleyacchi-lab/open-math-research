import U2OneNativeClippedPointAtWidthOneAndProfileOneLimitsEveryUnmixedOrDualProfileToAtMostOneBeyondItsUnroundedPhysicalRoomDec27
namespace RectangularH3.Bank29
/-- No search in k. Native cut width 1 is *before* the clipping threshold,
and its original profile p=1 tests E-1≤r-c. Thus replacing the clipped
test by a presumed certificate beyond one spare unit is impossible. -/
theorem u2_every_original_clipped_bank_at_any_owner_count_necessarily_has_at_most_one_extra_unit_dec27
 {a b c r k:ℕ}(h:V24U2.Test a b c r k):c+(a*b-r)≤r+1:=by
 obtain ⟨km,ma,bb,lc,le,_pays,_mass,widths⟩:=h
 have bl:1<L a b:=by unfold L;omega
 have cpos:0<c:=by omega
 have ep:1≤a*b-r:=by omega
 have small:¬(k-1)+(a-1)≤1:=by omega
 have tested:=widths ⟨1,bl⟩
 change V24U2.cut a (L a b) (a*b-r) c r k 1 at tested
 rw[V24U2.cut,if_neg small] at tested
 exact V24U2.u2_the_original_width_one_profile_one_forces_one_unit_of_room_or_less_in_every_actual_bank_dec27 cpos ep tested
/-- Applies to every owner j, both alternatives in the original Bank89,
even if every original Feasible and physical bank budget succeeds. -/
theorem u2_more_than_one_spare_unit_excludes_every_original_single_owner_bank_sector_without_enumerating_any_pivot_dec27
 {a b c:ℕ}(over:expected a b c+1<c+deficit a b c):
 ∀ j:ℕ,¬Accept89 a b c j:=by
 intro j old
 obtain ⟨_,_,_,h|h⟩:=old
 · have bound:=h.2.2.1
   unfold deficit at over
   omega
 · have bound:=u2_every_original_clipped_bank_at_any_owner_count_necessarily_has_at_most_one_extra_unit_dec27 h
   unfold deficit at over
   omega
end RectangularH3.Bank29
