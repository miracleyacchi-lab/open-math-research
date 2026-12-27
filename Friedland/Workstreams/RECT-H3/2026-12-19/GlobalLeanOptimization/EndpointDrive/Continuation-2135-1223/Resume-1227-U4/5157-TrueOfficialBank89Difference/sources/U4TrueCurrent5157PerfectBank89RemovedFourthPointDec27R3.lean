import U4Fourth198OutsidePhysicalSixSectorDec27R2
import U4Candidate51By57By848ActualCanonicalGNonhitDec27
import U4Candidate51By57By848OldWExactlyTwoStillUnpaidGatesDec27R2
import U4OriginalGrouped132At5157HardPerfectBankViaLinkedThresholdCountsDec27R2
import U2U4FiveOwnerBalancedQuotaUpToHeightSevenFromOnlyTheOriginalNaturalBudgetsDec27
import U4EveryScopeOutsideOriginalAnyOwnerBank89Dec27
import U4WholeTrueUpperQuadraticFourthPortDec27
namespace RectangularH3.Backwards107.YearEnd
set_option autoImplicit false
/-- No original native high gate can meet its two physical capacity tests
at the first actual perfect-rank candidate of the new arbitrary-owner bank. -/
theorem original_high_native_gate_really_misses_the_51_57_848_perfect_rank_dec27:
 ¬highNatPhysicalHit0306 51 57 848:=by
 rintro ⟨k,u,kpos,ka,kb,ar,br,rr,cr,ep,capacity,_,stock,row,_⟩
 change 323≤k*(57-k) at capacity
 by_cases ksmall:k≤6
 · have lim:k*(57-k)≤6*(57-6):=by
     by_cases kvery:k≤5
     · calc
       _≤k*57:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
       _≤5*57:=Nat.mul_le_mul_right _ kvery
       _≤_:=by decide
     · have eq:k=6:=by omega
       rw[eq]
   omega
 have kl:7≤k:=by omega
 have up:1≤u:=by
   by_contra! uz
   have eq:u=0:=by omega
   rw[eq,Nat.mul_zero] at row
   have z:0<k*(k-1):=Nat.mul_pos (by omega) (by omega)
   omega
 have bound:56≤(k+u)*k:=Nat.mul_le_mul (show 8≤k+u by omega) kl
 omega

/-- The actual previously unpaid fourth input point, not a proxy arithmetic
window: complete original W193 and canonical G nonhit, true rank-top/cap,
old six-mark and quadratic exclusions, hard original gates, and actual
unconditional GridSpan through the shared physical Bank29 witnesses. -/
theorem previous_actual_fourth_51_57_848_survived_both_old_fourth_removals_and_is_now_paid_by_the_true_bank89_dec27:
 Strict 51 57 848 ∧
 ScopeRankTopGuard0711 (fun a b c=>(RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c ∧ ¬ActualOriginalSixMarkWideSectorDec27 a b c) ∧ ¬ActualFourthQuadraticUpperRegionDec27 a b c) 51 57 848 ∧
 Cap (fun a b c=>(RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c ∧ ¬ActualOriginalSixMarkWideSectorDec27 a b c) ∧ ¬ActualFourthQuadraticUpperRegionDec27 a b c) 51 57 848 ∧
 L 51 57+5≤848 ∧ 3*57<deficit 51 57 848 ∧ 48≤51 ∧
 ¬RectangularH3.PaperPencil.highAllNatGate0218 51 57 848 (expected 51 57 848) ∧
 CurrentP71.hard 51 57 848 (expected 51 57 848) ∧
 trueOriginalQuotaAndPositiveBank89Dec27 51 57 848 ∧ GridSpan 51 57 848 (expected 51 57 848):=by
 obtain ⟨st,rk,top,hard0⟩:=actual_51_57_848_original_hard_and_rank_top_dec27
 have g0:=_root_.RectangularH3.Backwards107.original_grouped132_misses_the_51_57_848_perfect_rank_by_linked_edge_vertex_counts_dec27
 have floor0:¬effectiveFloorRawPeriodHit560185 51 57 848:=
   the_actual_unrestricted_old_133_raw_floor_is_impossible_for_every_perfect_original_marked_rank_above_twice_the_true_seam_Dec26 st (by decide) (by decide)
 have w:widthScoped0141 scopeAfterPureNatHigh0314 51 57 848:=
   (all_original_51_57_848_W_scope_is_exactly_its_true_grouped132_and_floor133_nonhits_dec27 original_high_native_gate_really_misses_the_51_57_848_perfect_rank_dec27).mpr ⟨g0,floor0⟩
 have oldP:RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 51 57 848:=
   ⟨w,the_actual_51_57_848_native_bank_point_is_outside_the_whole_unmodified_previous_official_supply_dec27⟩
 have six0:¬ActualOriginalSixMarkWideSectorDec27 51 57 848:=by unfold ActualOriginalSixMarkWideSectorDec27;decide
 have quad0:¬ActualFourthQuadraticUpperRegionDec27 51 57 848:=by unfold ActualFourthQuadraticUpperRegionDec27;decide
 have caps:∀P:Scope,Cap P 51 57 848:=by intro P _ _;decide
 have guard:ScopeRankTopGuard0711 (fun a b c=>(RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c ∧ ¬ActualOriginalSixMarkWideSectorDec27 a b c) ∧ ¬ActualFourthQuadraticUpperRegionDec27 a b c) 51 57 848:=⟨⟨⟨oldP,six0⟩,quad0⟩,by decide⟩
 have bank:Bank29.Accept89 51 57 848 4:=by
   refine ⟨by decide,by decide,?_,Or.inl ?_⟩
   · exact Bank29.u2_u4_five_owner_quota_from_the_literal_balanced_height_and_the_three_native_natural_budgets_dec27 51 57 (deficit 51 57 848) (by decide) (by decide) (by decide) (by decide) (by decide)
   · unfold Bank29.Test Bank29.Ends Bank29.Flat
     dsimp only
     decide
 exact ⟨st,guard,caps _,by decide,by decide,by decide,
   original_high_native_gate_really_misses_the_51_57_848_perfect_rank_dec27,
   rk.symm ▸ hard0,⟨4,bank⟩,Bank29.apply89 st bank⟩
#check @previous_actual_fourth_51_57_848_survived_both_old_fourth_removals_and_is_now_paid_by_the_true_bank89_dec27
#print axioms previous_actual_fourth_51_57_848_survived_both_old_fourth_removals_and_is_now_paid_by_the_true_bank89_dec27
end RectangularH3.Backwards107.YearEnd
