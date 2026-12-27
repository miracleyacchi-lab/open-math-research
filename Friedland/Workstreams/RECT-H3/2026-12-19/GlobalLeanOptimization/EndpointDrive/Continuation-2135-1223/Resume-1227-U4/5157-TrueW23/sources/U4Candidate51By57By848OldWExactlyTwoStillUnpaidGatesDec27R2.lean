import U4True1037OriginalWOnCanonicalRootDec27
import Mathlib.Tactic.Tauto
namespace RectangularH3.Backwards107
private theorem six_degree_forbids_this_actual_rank_with_deficit_below_six_b_dec27 {a b c t:ℕ}
 (_ha:4≤a)(ab:a≤b)(ht:6≤t)(slot:2*t+1≤a)(small:deficit a b c<6*b)
 (amount:deficit a b c=t*(L a b-t+1)):False:=by
 have l:L a b+2=a+b:=by unfold L;omega
 have z:=Nat.mul_le_mul ht (show b≤L a b-t+1 by omega)
 omega
theorem seven_original_period_and_rotated_G9_gates_miss_below_six_b_above_both_seams_dec27
 {a b c:ℕ}(ha:16≤a)(ab:a≤b)(ex:3*b<deficit a b c)(stop:deficit a b c<6*b)
 (ex2:L a b+b<deficit a b c):
 ¬(secondActualHit2258 a b c ∨ thirdG9EvenWideHitP371300 a b c ∨ thirdG9OddWideHit1444 a b c ∨
 thirdG9MixedHit1702 a b c ∨ thirdG9FullRankTopHit0615 a b c ∨ partialRemainderHit2101 a b c ∨ arbitraryColourPlanHit2135 a b c):=by
 let l:=L a b; let E:=deficit a b c;let r:=expected a b c
 change l+b<E at ex2;change 3*b<E at ex;change E<6*b at stop
 have area:E+r=a*b:=by
  change a*b-expected a b c+expected a b c=a*b
  change 3*b<a*b-expected a b c at ex
  omega
 have kill {t:ℕ} (ht:6≤t)(ta:2*t+1≤a)(eq:r+t*(L a b-t+1)=a*b):False:=
  six_degree_forbids_this_actual_rank_with_deficit_below_six_b_dec27 (c:=c) (by omega) ab ht ta stop (by change E=_;omega)
 rintro (w|w|w|w|w|w|w)
 · obtain x|x:=w <;> have eq:=x.2.1 <;> change E=l+2 at eq <;> omega
 · obtain ⟨u,q,v,t,H⟩:=w
   exact kill (t:=t) (by tauto) (by tauto) (by change expected a b c+_=a*b;tauto)
 · obtain ⟨u,q,v,t,H⟩:=w
   exact kill (t:=t) (by tauto) (by tauto) (by change expected a b c+_=a*b;tauto)
 · obtain ⟨u,q,v,t,H⟩:=w
   exact kill (t:=t) (by tauto) (by tauto) (by change expected a b c+_=a*b;tauto)
 · obtain ⟨_,_,t,st,atop,d,_⟩:=w
   exact six_degree_forbids_this_actual_rank_with_deficit_below_six_b_dec27 (by omega) ab st atop stop d
 · obtain ⟨m,s,k,p,_,_,pp,_,_,ps,kb,eq,_⟩:=w
   have lo:=Nat.mul_le_mul_right s (show 1≤p by omega)
   have sm:s≤m:=by omega
   have lim:=Nat.mul_le_mul_left k sm
   change E=l+k*s at eq;omega
 · obtain ⟨d,q,u,v,db,eq,_⟩:=w
   change E=l+d at eq
   omega
end RectangularH3.Backwards107
namespace RectangularH3.Backwards107.YearEnd
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
/-- Complete true arithmetic and hard pencil entry at the candidate. This
only reduces historical W to its two actual still-unpaid gates; it does not
claim their negation, or all previous canonical G nonhit. -/
theorem actual_51_57_848_original_hard_and_rank_top_dec27:
 Strict 51 57 848 ∧ expected 51 57 848=2584 ∧ 848=smallRankHigh0225 51 57 2584 ∧ CurrentP71.hard 51 57 848 2584:=by
 refine ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,?_⟩
 exact actual_three_axis_hard_from_one_scalar_pivot_gap_and_two_axis_ceil_slacks_Dec25 (T:=6)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem all_original_51_57_848_W_scope_is_exactly_its_true_grouped132_and_floor133_nonhits_dec27
 (n134:¬highNatPhysicalHit0306 51 57 848):
 widthScoped0141 scopeAfterPureNatHigh0314 51 57 848 ↔
 (¬thirdExactGroupedHit0031 51 57 848 ∧ ¬effectiveFloorRawPeriodHit560185 51 57 848) :=by
 obtain ⟨st,rk,top,hard0⟩:=actual_51_57_848_original_hard_and_rank_top_dec27
 have hard:CurrentP71.hard 51 57 848 (expected 51 57 848):=rk.symm ▸ hard0
 have caps:∀P:Scope,Cap P 51 57 848:=by intro P _ _; decide
 have sp:=@u2_true_hard_with_two_original_remainders_beyond_one_excludes_both_old_spare_and_band_hits 51 57 848 st hard (by decide) (by decide)
 have mt:=@U1AllOwner.old_matching_ruled_out_by_existing_three_axis_doubled_costs 51 57 848 6 (by decide) (by decide) (by decide) (by decide)
 have old:=@U1AllOwner.current_original_hard_excludes_the_two_old_three_axis_pencils 51 57 848 hard
 have ng:=@seven_original_period_and_rotated_G9_gates_miss_below_six_b_above_both_seams_dec27 51 57 848 (by decide) (by decide) (by decide) (by decide) (by decide)
 have n65:¬evenPureQuotaHit1858 51 57 848:=fun x=> (by decide:¬51∣2*expected 51 57 848) (mandatory_axis_divisibility_of_twice_the_genuine_rank_for_every_old_even_quota_Dec25 x)
 have n66:¬pureNumericRosterHit1858 51 57 848:=by
   intro x
   have v:=every_actual_historical_sixty_six_pure_roster_satisfies_the_sevenfold_true_stock_boundary_without_scanning_any_classes_Dec26 (by decide) (by decide) x
   change 7*2584+2*51≤4*(51*57) at v
   omega
 have mixed:¬(paddedMixedLongHit2135 51 57 848∨rosterMixedLongHit2227 51 57 848):=by
   intro x
   have u:=either_historical_padded_or_roster_mixed_long_gate_requires_three_true_owner_masses_and_one_strict_room_per_receiver_in_every_dimension_dec26 x
   change 3*2584+51≤2*(51*57) at u
   omega
 have num:NumericalWideOriginalHistoricalGateReductionConditionsDec26 51 57 848:=by
   unfold NumericalWideOriginalHistoricalGateReductionConditionsDec26
   decide
 have width:V24WidthComplement0141 51 57 848:=by
   intro _ hc
   have one:1≤51*(848-L 51 57)-1:=by decide
   calc 2*57 ≤ 1*(2*51-4+(848-L 51 57)):=by decide
        _≤(51*(848-L 51 57)-1)*(2*51-4+(848-L 51 57)):=Nat.mul_le_mul_right _ one
 have raw:scopeAfterPureNatHigh0314 51 57 848 ↔ (¬thirdExactGroupedHit0031 51 57 848 ∧ ¬effectiveFloorRawPeriodHit560185 51 57 848):=by
   rw[above_the_wide_true_six_owner_rank_the_whole_historical_P71_scope_iff_its_few_literally_untrimmed_pencil_and_quota_predicates_Dec26 num caps]
   constructor
   · intro all0
     exact ⟨all0 thirdExactGroupedHit0031 (by change thirdExactGroupedHit0031 ∈ [RectangularH3.Backwards107.bandCheapHit0158, RectangularH3.Backwards107.allPencilSpareHit0243, RectangularH3.Backwards107.allBoundaryMatchingHit0702, RectangularH3.Backwards107.secondActualHit2258, RectangularH3.Backwards107.oddPencilActualHit2320, RectangularH3.Backwards107.mixedPencilActualHit2342, RectangularH3.Backwards107.thirdG9EvenWideHitP371300, RectangularH3.Backwards107.thirdG9OddWideHit1444, RectangularH3.Backwards107.thirdG9MixedHit1702, RectangularH3.Backwards107.evenPureQuotaHit1858, RectangularH3.Backwards107.pureNumericRosterHit1858, RectangularH3.Backwards107.cyclicShiftNativeHit0338, RectangularH3.Backwards107.activePermutationHit0338, RectangularH3.Backwards107.activeGroupedHit0411, RectangularH3.Backwards107.thirdG9FullRankTopHit0615, RectangularH3.Backwards107.partialRemainderHit2101, RectangularH3.Backwards107.arbitraryColourPlanHit2135, RectangularH3.Backwards107.paddedMixedLongHit2135, RectangularH3.Backwards107.rosterMixedLongHit2227, RectangularH3.Backwards107.thirdExactDonorHit0031, RectangularH3.Backwards107.thirdExactGroupedHit0031, RectangularH3.Backwards107.effectiveFloorRawPeriodHit560185, RectangularH3.Backwards107.highNatPhysicalHit0306];simp),all0 effectiveFloorRawPeriodHit560185 (by change effectiveFloorRawPeriodHit560185 ∈ [RectangularH3.Backwards107.bandCheapHit0158, RectangularH3.Backwards107.allPencilSpareHit0243, RectangularH3.Backwards107.allBoundaryMatchingHit0702, RectangularH3.Backwards107.secondActualHit2258, RectangularH3.Backwards107.oddPencilActualHit2320, RectangularH3.Backwards107.mixedPencilActualHit2342, RectangularH3.Backwards107.thirdG9EvenWideHitP371300, RectangularH3.Backwards107.thirdG9OddWideHit1444, RectangularH3.Backwards107.thirdG9MixedHit1702, RectangularH3.Backwards107.evenPureQuotaHit1858, RectangularH3.Backwards107.pureNumericRosterHit1858, RectangularH3.Backwards107.cyclicShiftNativeHit0338, RectangularH3.Backwards107.activePermutationHit0338, RectangularH3.Backwards107.activeGroupedHit0411, RectangularH3.Backwards107.thirdG9FullRankTopHit0615, RectangularH3.Backwards107.partialRemainderHit2101, RectangularH3.Backwards107.arbitraryColourPlanHit2135, RectangularH3.Backwards107.paddedMixedLongHit2135, RectangularH3.Backwards107.rosterMixedLongHit2227, RectangularH3.Backwards107.thirdExactDonorHit0031, RectangularH3.Backwards107.thirdExactGroupedHit0031, RectangularH3.Backwards107.effectiveFloorRawPeriodHit560185, RectangularH3.Backwards107.highNatPhysicalHit0306];simp)⟩
   · rintro ⟨g0,floor0⟩
     have d0:¬thirdExactDonorHit0031 51 57 848:=fun x=>g0 (the_authentic_historical_131_one_donor_gate_is_contained_in_the_original_132_grouped_gate_at_every_dimension_dec26 x)
     have cyclic:¬cyclicShiftNativeHit0338 51 57 848:=fun x=>d0 (each_original_cyclic_shift_with_nontrivial_third_rotation_is_already_an_original_131_donor_during_the_exact_rank_test_dec26 (by decide) (by decide) x)
     have perm:¬activePermutationHit0338 51 57 848:=fun x=>d0 (the_original_92_permutation_gate_is_an_original_131_gate_at_every_dimension_at_least_three_dec26 (by decide) x)
     have group:¬activeGroupedHit0411 51 57 848:=fun x=>g0 (the_original_93_grouped_gate_is_an_original_132_gate_at_every_dimension_at_least_three_dec26 (by decide) x)
     exact (List.forall_mem_cons.mpr ⟨sp.2, (List.forall_mem_cons.mpr ⟨sp.1, (List.forall_mem_cons.mpr ⟨mt, (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inl x)), (List.forall_mem_cons.mpr ⟨old.1, (List.forall_mem_cons.mpr ⟨old.2, (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inl x))), (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inr (Or.inl x)))), (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inr (Or.inr (Or.inl x))))), (List.forall_mem_cons.mpr ⟨n65, (List.forall_mem_cons.mpr ⟨n66, (List.forall_mem_cons.mpr ⟨cyclic, (List.forall_mem_cons.mpr ⟨perm, (List.forall_mem_cons.mpr ⟨group, (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x)))))), (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x))))))), (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x))))))), (List.forall_mem_cons.mpr ⟨(fun x=>mixed (Or.inl x)), (List.forall_mem_cons.mpr ⟨(fun x=>mixed (Or.inr x)), (List.forall_mem_cons.mpr ⟨d0, (List.forall_mem_cons.mpr ⟨g0, (List.forall_mem_cons.mpr ⟨floor0, (List.forall_mem_cons.mpr ⟨n134, (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
 exact ⟨fun w=>raw.mp w.1,fun x=>⟨raw.mpr x,width⟩⟩
#check @actual_51_57_848_original_hard_and_rank_top_dec27
#print axioms actual_51_57_848_original_hard_and_rank_top_dec27
#check @all_original_51_57_848_W_scope_is_exactly_its_true_grouped132_and_floor133_nonhits_dec27
#print axioms all_original_51_57_848_W_scope_is_exactly_its_true_grouped132_and_floor133_nonhits_dec27
end RectangularH3.Backwards107.YearEnd
