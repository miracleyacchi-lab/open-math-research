import U4RemainingOriginalThresholdsAndNativePerfect1037RayDec27
namespace RectangularH3.Backwards107.YearEnd
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
/-- The old 134 gate only needs its genuine four-by-one record, together with
the already known raw scalar rank upper bound. No separate high geometric module is imported. -/
theorem the_single_original_four_by_one_old_134_pair_already_fails_as_soon_as_the_actual_rank_is_below_four_times_the_third_axis_and_the_native_deficit_is_in_its_unrounded_band_Dec26
 {a b c:ℕ}(axis:16≤a)(_ab:a≤b)(bw:64≤b)(hi:3*b<deficit a b c)
 (sector:2*deficit a b c≤7*(b-6))(bulk:3*L a b≤deficit a b c+8)
 (small0:expected a b c<4*c):¬highNatPhysicalHit0306 a b c:=by
 let l:=L a b;let E:=deficit a b c;let r:=expected a b c
 have len:l+2=a+b:=by dsimp[l,L];omega
 change 3*b<E at hi;change 2*E≤7*(b-6) at sector;change 3*l≤E+8 at bulk
 have small:r<4*c:=small0
 rintro ⟨k,u,hk,_,hkb,_,_,_,hcle,_,hlo,hhi,hroom,_,hall⟩
 change E≤k*(b-k) at hlo;change (k-1)*(b-k)≤E at hhi
 have k8:8*k≤b:=by
  by_cases kk:8≤k
  · have z:=Nat.mul_le_mul_right k (show 8≤k+u by omega)
    omega
  · omega
 have four:k=4:=by
  by_cases low:k≤3
  · have h:=Nat.mul_le_mul_right (b-k) low;omega
  by_contra bad
  have p:=Nat.mul_le_mul_right (b-k) (show 4≤k-1 by omega)
  omega
 subst k
 have core: a*b-expected a b c=E:=rfl
 have test:=hall 4 1 (by omega) (by decide) (by omega)
 dsimp only at test
 rw[core] at test
 change c≤r at hcle
 apply test
 · change 1+(r-c)*4-r*3≤4*(E-4)
   omega
 · change 1+(r-c)*4-r*3 + 4*((b-4)+(a-4)+(4-1))*(4-1) ≤ 4*(E-4)+4*1*(4-1)
   omega
 · intros m hsize;omega
#print axioms the_single_original_four_by_one_old_134_pair_already_fails_as_soon_as_the_actual_rank_is_below_four_times_the_third_axis_and_the_native_deficit_is_in_its_unrounded_band_Dec26
theorem the_only_historical_gate_that_needs_any_new_information_on_the_whole_physically_spanned_unbounded_perfect_1037_family_is_the_literal_floor_133_Dec26 (n:ℕ):
 let a:=1037;let b:=52000+5185*n;let c:=15806965+1576240*n
 widthScoped0141 scopeAfterPureNatHigh0314 a b c ↔ ¬effectiveFloorRawPeriodHit560185 a b c:=by
 dsimp only
 let a:ℕ:=1037;let b:=52000+5185*n;let c:=15806965+1576240*n;let r:=53743681+5359216*n;let E:=180319+17629*n
 obtain ⟨st,rk,ed,nxt,caps,hard0,exact0,balance,wide0,gap,upper,seeds,aspect⟩:=every_width_on_the_unbounded_one_thousand_thirty_seven_axis_seventeen_fifths_line_has_its_real_perfect_native_rank_and_all_genuine_pencil_exclusions_Dec26 n
 obtain ⟨ra,rb,nondiv,bills,front,crossB,crossC,height,pure,mass⟩:=the_true_unbounded_1037_perfect_high_grid_never_has_a_spare_or_even_quota_remainder_and_always_pays_every_original_unrounded_matching_exclusion_Dec26 n
 have hard:CurrentP71.hard a b c (expected a b c):=rk.symm ▸ hard0
 have ar:(expected a b c)%a=r%a:=congrArg (·%a) rk
 have br:(expected a b c)%b=r%b:=congrArg (·%b) rk
 have sp:=@u2_true_hard_with_two_original_remainders_beyond_one_excludes_both_old_spare_and_band_hits a b c st hard (by rw[ar,ra];decide) (by rw[br,rb];omega)
 have mt:=@U1AllOwner.old_matching_ruled_out_by_existing_three_axis_doubled_costs a b c 6 (by rw[rk];exact bills) (by rw[rk];exact front) (by rw[rk];exact crossB) (by rw[rk];exact crossC)
 have old:=@U1AllOwner.current_original_hard_excludes_the_two_old_three_axis_pencils a b c hard
 have L0:L a b=53035+5185*n:=by dsimp[L,a,b];omega
 have hi:3*b<deficit a b c:=ed.symm ▸ gap
 have qs:2*deficit a b c≤7*(b-6):=ed.symm ▸ upper
 have ng:=@all_seven_unchanged_original_period_and_rotated_G9_gates_miss_the_entire_six_owner_high_deficit_sector_Dec26 a b c (by decide) st.ordered₁ hi qs (by rw[ed,L0];dsimp[b];omega)
 have n65:¬evenPureQuotaHit1858 a b c:=fun x=>nondiv (rk ▸ mandatory_axis_divisibility_of_twice_the_genuine_rank_for_every_old_even_quota_Dec25 x)
 have n66:¬pureNumericRosterHit1858 a b c:=by
   intro x;have v:=every_actual_historical_sixty_six_pure_roster_satisfies_the_sevenfold_true_stock_boundary_without_scanning_any_classes_Dec26 (by decide) (by dsimp[b];omega) x
   rw[rk] at v;exact (not_le_of_gt pure) v
 have g0:¬thirdExactGroupedHit0031 a b c:=by
   intro old132
   let Q:=46800+4667*n
   have ea:E+r=a*b:=by dsimp[E,r,a,b];omega
   have zero:(r:ℤ)*((a:ℤ)+b+c-2)-(a:ℤ)*b*c=0:=by dsimp[a,b,c,r];ring
   have u0:2*b<r:=by dsimp[b,r];omega
   have v0:c<r:=by dsimp[c,r];omega
   have u1:0<(r:ℤ)-2*b:=by omega
   have v1:0<(r:ℤ)-c:=by omega
   have lh:0<b-Q-4:=by dsimp[b,Q];omega
   have bigQ:0<Q:=by dsimp[Q];omega
   have cap:=@an_actual_original_grouped_allocation_above_two_free_rows_obeys_every_two_threshold_capacity_dec26 a b c r E Q 0 old132 rk ea u0.le zero u1 v1 (by dsimp[b,Q];omega) lh bigQ
   have lo:2*(E-2*a)/(b-Q-4)≤69:=by
     have t:2*(E-2*a)<70*(b-Q-4):=by dsimp[E,a,b,Q];omega
     have u:=(Nat.div_lt_iff_lt_mul lh).mpr t;omega
   have hiq:(E-2*a)/Q≤3:=by
     have t:E-2*a<4*Q:=by dsimp[E,a,Q];omega
     have u:=(Nat.div_lt_iff_lt_mul bigQ).mpr t;omega
   have short:b*69+c*3<r:=by dsimp[b,c,r];omega
   exact (not_le_of_gt short) (cap.trans (Nat.add_le_add (Nat.mul_le_mul_left b lo) (Nat.mul_le_mul_left c hiq)))
 have d0:¬thirdExactDonorHit0031 a b c:=fun x=>g0 (the_authentic_historical_131_one_donor_gate_is_contained_in_the_original_132_grouped_gate_at_every_dimension_dec26 x)
 have cyclic:¬cyclicShiftNativeHit0338 a b c:=fun x=>d0 (each_original_cyclic_shift_with_nontrivial_third_rotation_is_already_an_original_131_donor_during_the_exact_rank_test_dec26 (by decide) (by decide) x)
 have perm:¬activePermutationHit0338 a b c:=fun x=>d0 (the_original_92_permutation_gate_is_an_original_131_gate_at_every_dimension_at_least_three_dec26 (by decide) x)
 have group:¬activeGroupedHit0411 a b c:=fun x=>g0 (the_original_93_grouped_gate_is_an_original_132_gate_at_every_dimension_at_least_three_dec26 (by decide) x)
 have mixed:¬(paddedMixedLongHit2135 a b c∨rosterMixedLongHit2227 a b c):=by intro x;have u:=either_historical_padded_or_roster_mixed_long_gate_requires_three_true_owner_masses_and_one_strict_room_per_receiver_in_every_dimension_dec26 x;rw[rk] at u;exact (not_le_of_gt mass) u
 have n134:¬highNatPhysicalHit0306 a b c:=@the_single_original_four_by_one_old_134_pair_already_fails_as_soon_as_the_actual_rank_is_below_four_times_the_third_axis_and_the_native_deficit_is_in_its_unrounded_band_Dec26 a b c (by decide) st.ordered₁ (by dsimp[b];omega) hi qs (by rw[ed,L0];omega) (by rw[rk];dsimp[c];omega)
 have num:NumericalWideOriginalHistoricalGateReductionConditionsDec26 a b c:=by
   refine ⟨by decide,st.ordered₁,?_,?_,hi,?_⟩
   · dsimp[a,b,c];omega
   · rw[ed,L0];omega
   · rw[rk];dsimp[a,b];omega
 have width:V24WidthComplement0141 a b c:=by
   intro _ hc
   have t:5≤c-L a b:=by omega
   have one:1≤a*(c-L a b)-1:=by rw[L0];dsimp[a,c];omega
   calc 2*b ≤ 1*(2*a-4+(c-L a b)) := by simpa only [one_mul,L] using height.trans (Nat.le_add_left (c-(a+b-2)) (2*a-4))
        _ ≤ (a*(c-L a b)-1)*(2*a-4+(c-L a b)) := Nat.mul_le_mul_right _ one
 have raw : scopeAfterPureNatHigh0314 a b c ↔ ¬effectiveFloorRawPeriodHit560185 a b c := by
   rw[above_the_wide_true_six_owner_rank_the_whole_historical_P71_scope_iff_its_few_literally_untrimmed_pencil_and_quota_predicates_Dec26 num caps]
   constructor
   · intro all0;exact all0 effectiveFloorRawPeriodHit560185 (by change effectiveFloorRawPeriodHit560185 ∈ [RectangularH3.Backwards107.bandCheapHit0158, RectangularH3.Backwards107.allPencilSpareHit0243, RectangularH3.Backwards107.allBoundaryMatchingHit0702, RectangularH3.Backwards107.secondActualHit2258, RectangularH3.Backwards107.oddPencilActualHit2320, RectangularH3.Backwards107.mixedPencilActualHit2342, RectangularH3.Backwards107.thirdG9EvenWideHitP371300, RectangularH3.Backwards107.thirdG9OddWideHit1444, RectangularH3.Backwards107.thirdG9MixedHit1702, RectangularH3.Backwards107.evenPureQuotaHit1858, RectangularH3.Backwards107.pureNumericRosterHit1858, RectangularH3.Backwards107.cyclicShiftNativeHit0338, RectangularH3.Backwards107.activePermutationHit0338, RectangularH3.Backwards107.activeGroupedHit0411, RectangularH3.Backwards107.thirdG9FullRankTopHit0615, RectangularH3.Backwards107.partialRemainderHit2101, RectangularH3.Backwards107.arbitraryColourPlanHit2135, RectangularH3.Backwards107.paddedMixedLongHit2135, RectangularH3.Backwards107.rosterMixedLongHit2227, RectangularH3.Backwards107.thirdExactDonorHit0031, RectangularH3.Backwards107.thirdExactGroupedHit0031, RectangularH3.Backwards107.effectiveFloorRawPeriodHit560185, RectangularH3.Backwards107.highNatPhysicalHit0306];apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..) 
   · intro floor0
     exact (List.forall_mem_cons.mpr ⟨sp.2, (List.forall_mem_cons.mpr ⟨sp.1, (List.forall_mem_cons.mpr ⟨mt, (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inl x)), (List.forall_mem_cons.mpr ⟨old.1, (List.forall_mem_cons.mpr ⟨old.2, (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inl x))), (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inr (Or.inl x)))), (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inr (Or.inr (Or.inl x))))), (List.forall_mem_cons.mpr ⟨n65, (List.forall_mem_cons.mpr ⟨n66, (List.forall_mem_cons.mpr ⟨cyclic, (List.forall_mem_cons.mpr ⟨perm, (List.forall_mem_cons.mpr ⟨group, (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x)))))), (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x))))))), (List.forall_mem_cons.mpr ⟨(fun x=>ng (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x))))))), (List.forall_mem_cons.mpr ⟨(fun x=>mixed (Or.inl x)), (List.forall_mem_cons.mpr ⟨(fun x=>mixed (Or.inr x)), (List.forall_mem_cons.mpr ⟨d0, (List.forall_mem_cons.mpr ⟨g0, (List.forall_mem_cons.mpr ⟨floor0, (List.forall_mem_cons.mpr ⟨n134, (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
 exact ⟨fun w=>raw.mp w.1,fun x=>⟨raw.mpr x,width⟩⟩
#print axioms the_only_historical_gate_that_needs_any_new_information_on_the_whole_physically_spanned_unbounded_perfect_1037_family_is_the_literal_floor_133_Dec26
end RectangularH3.Backwards107.YearEnd
