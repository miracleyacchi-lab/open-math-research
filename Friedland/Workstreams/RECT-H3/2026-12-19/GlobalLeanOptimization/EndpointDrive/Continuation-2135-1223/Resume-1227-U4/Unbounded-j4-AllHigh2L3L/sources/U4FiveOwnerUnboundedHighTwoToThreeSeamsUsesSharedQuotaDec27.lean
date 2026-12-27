import U4FiveOwnerNativeScalarTestWholeTwoToThreeSeamsDec27R2
import U4OriginalCriticalCeilingForEntireTwoToThreeSeamsDec27R3
import U2U4FiveOwnerBalancedQuotaUpToHeightSevenFromOnlyTheOriginalNaturalBudgetsDec27
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.PaperPencil
set_option maxHeartbeats 1500000
/-- The same physical Bank29 with shared j4 quota proof: this entire native
region has no quadratic/aspect width restriction and no assumed geometry. -/
theorem u4_five_owner_bank_pays_every_original_high_two_to_three_seams_dec27
 {a b c:ℕ}(st:Strict a b c)(ha:48≤a)
 (elow:2*L a b≤deficit a b c)(ehigh:deficit a b c≤3*L a b):Bank29.Accept89 a b c 4:=by
 let E:=deficit a b c
 let d:=(E+4)/b+1
 have ab:=st.ordered₁
 have bp:0<b:=by omega
 have ldef:L a b=a+b-2:=rfl
 have dl:2≤d:=by
   have z:2≤(E+4)/b:=(Nat.le_div_iff_mul_le bp).mpr (by dsimp[E];omega)
   dsimp[d];omega
 have du:d≤6:=by
   have z:(E+4)/b<6:=(Nat.div_lt_iff_lt_mul bp).mpr (by dsimp[E];omega)
   dsimp[d];omega
 have reserve:4*d*(a-5)+16≤(b-1)*(a-7):=calc
   _≤24*(a-5)+16:=Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
   _≤47*(a-7):=by omega
   _≤_:=Nat.mul_le_mul_right _ (by omega)
 have feasible:=Bank29.u2_u4_five_owner_quota_from_the_literal_balanced_height_and_the_three_native_natural_budgets_dec27 a b E
   (by omega) dl (by change d≤7;omega) (by omega) reserve
 obtain ⟨height,room⟩:=u4_true_critical_ceiling_forces_five_seam_height_and_room_dec27 st ha elow ehigh
 refine ⟨by omega,by omega,feasible,Or.inl ?_⟩
 exact u4_five_owner_native_ends_every_two_to_three_seams_dec27 ha ab elow ehigh height room

theorem u4_five_owner_bank_unconditional_original_grid_every_high_two_to_three_seams_dec27
 {a b c:ℕ}(st:Strict a b c)(ha:48≤a)
 (elow:2*L a b≤deficit a b c)(ehigh:deficit a b c≤3*L a b):GridSpan a b c (expected a b c):=
 Bank29.apply89 st (u4_five_owner_bank_pays_every_original_high_two_to_three_seams_dec27 st ha elow ehigh)
#check @u4_five_owner_bank_unconditional_original_grid_every_high_two_to_three_seams_dec27
#print axioms u4_five_owner_bank_unconditional_original_grid_every_high_two_to_three_seams_dec27
#print axioms u4_five_owner_bank_pays_every_original_high_two_to_three_seams_dec27
end RectangularH3.Backwards107.YearEnd
