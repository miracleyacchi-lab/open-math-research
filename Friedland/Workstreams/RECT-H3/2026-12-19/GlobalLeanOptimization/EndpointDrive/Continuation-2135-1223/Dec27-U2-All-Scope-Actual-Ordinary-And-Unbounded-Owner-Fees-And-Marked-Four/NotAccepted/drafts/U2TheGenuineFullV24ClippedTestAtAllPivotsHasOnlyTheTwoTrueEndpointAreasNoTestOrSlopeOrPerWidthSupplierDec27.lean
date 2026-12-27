import U2AllIntegerFiftyAtEveryNativeWidthFollowsFromJustTwoEndpointAreasEvenWithinTheAdditionalClipUnitDec27
import U3U5TheSelectivelyReplayedOriginalV24BankPayloadAndUpperFiveOwnerGateDec27
namespace RectangularH3.V24U2
/-- Convert universally paid literal inequalities on p to the native
bounded checker, using the *same* vertex of the interval returned by (49). -/
theorem u2_bounded_native_check_succeeds_if_each_genuine_integer_profile_at_that_width_pays_fifty_dec27
 {E c r w B lo hi:ℕ}(cp:0<c)(wl:w≤lo)(eh:hi≤E)
 (good:∀p:ℕ,w≤p→p≤E→p*(E-p)<1+r*w-c*p+B*(p-w)):
 bounded E c r w B lo hi:=by
 let q:=r*w/c
 let v:=vertex (E+c) B lo (min q hi)
 let z:=vertex E B (max lo (q+1)) hi
 constructor
 · intro live
   change lo≤min q hi at live
   have a:lo≤v:=le_max_left _ _
   have b:v≤min q hi:=by unfold v vertex;omega
   have wv:=wl.trans a
   have ve:v≤E:=by omega
   have qv:c*v≤r*w:=by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le cp).mp (by omega:v≤q)
   have pay:=good v wv ve
   have e:v*(E-v)+v*v=v*E:=by rw [←Nat.mul_add,Nat.sub_add_cancel ve]
   have add:B*(v-w)+B*w=B*v:=by rw [←Nat.mul_add,Nat.sub_add_cancel wv]
   have sub:=Nat.sub_add_cancel (show c*v≤1+r*w by omega)
   change (E+c)*v+B*w<1+r*w+v*v+B*v
   nlinarith only [e,add,sub,pay]
 · intro live
   change max lo (q+1)≤hi at live
   have a:max lo (q+1)≤z:=le_max_left _ _
   have b:z≤hi:=by unfold z vertex;omega
   have ze:z≤E:=by omega
   have wz:w≤z:=by omega
   have qz:r*w<c*z:=by rw [Nat.mul_comm];exact (Nat.div_lt_iff_lt_mul cp).mp (by omega:q<z)
   have pay:=good z wz ze
   have e:z*(E-z)+z*z=z*E:=by rw [←Nat.mul_add,Nat.sub_add_cancel ze]
   have add:B*(z-w)+B*w=B*z:=by rw [←Nat.mul_add,Nat.sub_add_cancel wz]
   rw [Nat.sub_eq_zero_of_le (by omega:1+r*w≤c*z),Nat.zero_add] at pay
   change E*z+B*w<z*z+B*z
   nlinarith only [pay,e,add]
/-- This is the actual V24 Test, not a surrogate gate; no preverified
per-w or per-p facts, geometric suppliers, or 331-entry lists.  All tests
in this statement are on input dimensions only. -/
theorem u2_the_whole_original_clipped_test_at_every_owner_pivot_from_only_two_original_area_bills_and_true_integer_room_even_at_E_equals_r_minus_c_plus_one_dec27
 {a b c r k:ℕ}(km:4≤k)(ma:k≤a)(bb:2*(k-1)≤b)
 (lc:L a b<c)(le:L a b≤a*b-r)(pays:a*b-r+(k+1)≤r)(mass:a*b-r≤k*(L a b-k+1))
 (cr:c<r)(rc:r≤2*c)(rank:c*(a*b-r)≤r*L a b)(room:a*b-r≤r-c+1)
 (length:((k-1)+(a-1))+(k-1)≤L a b)
 (hi1:r^2≤k*c*(r-c))
 (hi0:r^2*(L a b-(((k-1)+(a-1))-1))≤k*c*(r-c)*(L a b-(((k-1)+(a-1))-1)-(k-1))):
 Test a b c r k:=by
 refine ⟨by omega,ma,bb,lc,le,pays,mass,?_⟩
 intro w
 let l:=L a b;let E:=a*b-r;let T:=(k-1)+(a-1)
 have cp:0<c:=by omega
 have all0:=RectangularH3.U2RealRankLineDec27.every_allowed_integer_profile_for_every_pre_threshold_and_full_support_width_is_paid_by_two_endpoint_areas_only_dec27 cp cr rc rank room length rfl hi1 hi0 w
 change cut a l E c r k w.val
 unfold cut
 by_cases mix:T≤w.val
 · rw[if_pos mix]
   apply u2_bounded_native_check_succeeds_if_each_genuine_integer_profile_at_that_width_pays_fifty_dec27 cp (le_max_left _ _) (min_le_left _ _)
   simpa only[if_pos mix] using all0
 · rw[if_neg mix]
   apply (exactTwo cp (w.isLt.le.trans le)).mpr
   simpa only[if_neg mix] using all0
end RectangularH3.V24U2
