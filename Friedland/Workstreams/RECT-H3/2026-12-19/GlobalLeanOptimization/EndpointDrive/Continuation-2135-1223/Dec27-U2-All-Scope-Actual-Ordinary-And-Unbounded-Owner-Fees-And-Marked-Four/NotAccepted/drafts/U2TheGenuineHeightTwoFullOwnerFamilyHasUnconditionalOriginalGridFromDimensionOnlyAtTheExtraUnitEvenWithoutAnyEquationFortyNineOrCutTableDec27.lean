import U2TheGenuineFullV24ClippedTestAtAllPivotsHasOnlyTheTwoTrueEndpointAreasNoTestOrSlopeOrPerWidthSupplierDec27
import U2AllTheMaximalAllowedOwnerQuotasAtEveryActualHeightTwoWidthAreExactlyTwoScalarIntegerInequalitiesDec27
namespace RectangularH3.Bank29
theorem u2_the_original_grid_at_any_maximal_height_two_pivot_follows_from_pure_dimensions_on_the_additional_unit_region_without_a_frame_cut_or_supplied_fifty_at_any_width_dec27
 {a b c r E l k:ℕ}(st:Strict a b c)(h:7≤a)(rk:r=expected a b c)(ee:E=a*b-r)(ll:l=L a b)(kk:k=a-1)
 (lc:l<c)(le:l≤E)(cr:c<r)(rc:r≤2*c)(rank:c*E≤r*l)(room:E≤r-c+1)
 (height:E+(a-2)<2*b)(slots:2*(a-2)≤b-1)(area:a*(a-2)≤E+a-3)
 (width:(k-1)+(a-1)+(k-1)≤l)(h1:r^2≤k*c*(r-c))
 (h0:r^2*(l-((k-1+(a-1))-1))≤k*c*(r-c)*(l-((k-1+(a-1))-1)-(k-1))):
 GridSpan a b c (expected a b c):=by
 subst k;subst l;subst E;subst r
 have ab:=st.ordered₁
 have lsum:L a b+2=a+b:=by unfold L;omega
 have cap:expected a b c<a*b:=(expected_pos_lt_product st).2
 have tot: a*b-expected a b c+expected a b c=a*b:=Nat.sub_add_cancel cap.le
 have many:7*b≤a*b:=Nat.mul_le_mul_right b h
 have eq:(a-1)*b+b=a*b:=by rw [←Nat.succ_mul,show a-1+1=a by omega]
 have n:L a b-(a-1)+1=b:=by omega
 have gate:=RectangularH3.V24U2.u2_the_whole_original_clipped_test_at_every_owner_pivot_from_only_two_original_area_bills_and_true_integer_room_even_at_E_equals_r_minus_c_plus_one_dec27 (k:=a-1) (by omega) (by omega) (by omega) lc le (by omega) (by rw[n];omega) cr rc rank room width h1 h0
 apply u2_whole_height_two_full_pivot_stratum_from_the_two_exact_integer_bills_and_one_original_flat_or_clipped_gate_dec27 st h (by omega) height slots area
 exact Or.inr gate
end RectangularH3.Bank29
