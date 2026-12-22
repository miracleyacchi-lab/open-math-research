import FirstAxis447CutPureRoster1858
import FirstAxis810171104Live2033
import PureNumericRosterMultiCount1949

namespace RectangularH3.Backwards107
open ShortPencil.Wide EarlyTransport46
open scoped BigOperators
set_option maxRecDepth 4000


theorem first_axis_81017_p37_live1949 :
    Strict 8 10 17 ∧ scopeAfterG29D2425660203 8 10 17 ∧
      Cap scopeAfterG29D2425660203 8 10 17 := by
  obtain ⟨hs,h0,_⟩ := first_axis_81017_point1104_live1949
  have hr : expected 8 10 17 = 42 := by decide +kernel
  have hcap (P : Scope) : Cap P 8 10 17 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 8 10 17 := by
    intro h
    exact (by decide : ¬ 350 ≤ 10) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 8 10 17 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 8 10 17 := by
    rintro ⟨k,n,B,_,_,_,_,_,_,_,_,_,hbound,_,_⟩
    norm_num [deficit,hr,L] at hbound
  have h42 : ¬ wingA17Next5Hit2018 8 10 17 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 8 10 17 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 8 10 17 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 8 10 17 := by
    intro h
    exact (by decide : ¬ 25 ≤ 8) h.1
  have h46 : ¬ d8PaperHit2232 8 10 17 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 8 10 17 := by
    intro h
    exact (by decide : ¬ 25 ≤ 8) h.1
  have h48 : ¬ secondActualHit2258 8 10 17 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 8 10 17 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 8 10 17 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 8 10 17 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,_,t,u,_,_,_,hslot,hneed,_,hx⟩ | ⟨_,hp,_⟩ | ⟨_,hp,_⟩)
    · norm_num [L] at hslot hneed
      have hu : u≤2 := by omega
      interval_cases u <;> norm_num at hx
    · norm_num at hp
    · norm_num at hp
  have h52 : ¬ mixedPencilActualHit2342 8 10 17 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,_,t,u,_,_,_,hslot,hneed,_,hx⟩ | ⟨_,_,hp,_⟩ | ⟨_,_,hp,_⟩)
    · norm_num [L] at hslot hneed hx
      omega
    · norm_num at hp
    · norm_num at hp
  have h53 : ¬ d2Literal458Hit2342 8 10 17 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 8 10 17 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 8 10 17 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 8 10 17 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 8 10 17 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 8 10 17 := by unfold fixedD242566Hit0203; decide +kernel
  refine ⟨hs,?_,hcap _⟩
  refine ⟨?_,hcap _,h58⟩
  refine ⟨?_,hcap _,h57⟩
  refine ⟨?_,hcap _,h56⟩
  refine ⟨?_,hcap _,h55⟩
  refine ⟨?_,hcap _,h54⟩
  refine ⟨?_,hcap _,h53⟩
  refine ⟨?_,hcap _,h52⟩
  refine ⟨?_,hcap _,h51⟩
  refine ⟨?_,hcap _,h50⟩
  refine ⟨?_,hcap _,h49⟩
  refine ⟨?_,hcap _,h48⟩
  refine ⟨?_,hcap _,h47⟩
  refine ⟨?_,hcap _,h46⟩
  refine ⟨?_,hcap _,h45⟩
  refine ⟨?_,hcap _,h44⟩
  refine ⟨?_,hcap _,h43⟩
  refine ⟨?_,hcap _,h42⟩
  refine ⟨?_,hcap _,h41⟩
  refine ⟨?_,hcap _,h40⟩
  exact ⟨h0,hcap _,h39⟩



/-- Exact non-vacuity check for the new candidate on the latest accepted P4.
The proof does not assume GridSpan or any numerical witness. -/
theorem first_axis_81017_p4_live1949 : Strict 8 10 17 ∧
    scopeAfterFirstAxis4471858 8 10 17 ∧ Cap scopeAfterFirstAxis4471858 8 10 17 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_81017_p37_live1949
  have hD : ¬fixedD242772Hit0203 8 10 17 := by unfold fixedD242772Hit0203; decide +kernel
  have hG : ¬thirdG9WideBudget1818 8 10 17 := by
    rintro ⟨u,q,v,t,h⟩
    have hn := h.tmin
    have ha := h.amin
    omega
  have hCent : ¬centered157Hit1818 8 10 17 := by unfold centered157Hit1818; decide +kernel
  have hC (P : Scope) : Cap P 8 10 17 := fun _ _ => by decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 8 10 17 :=
    (g9_wide_budget_native_scope_exact1818 hs).mpr ⟨⟨hp,hc,hD⟩,hC _,hG,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 8 10 17 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 8 10 17 := ⟨h0,hC _,h1n⟩
  have hr : expected 8 10 17=42 := by decide +kernel
  have h2n : ¬evenPureQuotaHit1858 8 10 17 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    have htotal := hN.ownerTotal
    norm_num [hr] at htotal
    have hn : n=4 := by omega
    subst n
    omega
  have h2 : scopeAfterEvenPureQuota1858 8 10 17 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 8 10 17 := by
    rintro ⟨w0⟩
    let w : PureNumericRoster1858 8 10 17 42 := w0
    have hk : w.k=1 := by
      have hz := (w.d (0 : Fin 8)).isLt
      by_contra hh
      have hmul := pure_roster_multiclass_count_bound1949 w (by omega)
      omega
    let j := w.d (0 : Fin 8)
    have hrow (i : Fin 8) : 10+w.w j=w.M i+w.M (finRotate 8 i) := by
      have hi : w.d i=j := Fin.ext (by have h1 := (w.d i).isLt; have h2 := j.isLt; omega)
      have hf : 10≤w.M i+w.M (finRotate 8 i) := by
        simpa only [Equiv.symm_apply_apply,Nat.add_comm] using w.full (finRotate 8 i)
      have hh := w.weights i
      rw [hi] at hh
      omega
    have hrot : (∑ i : Fin 8, w.M (finRotate 8 i))=42 :=
      (Fintype.sum_equiv (finRotate 8) _ _ (fun _ => rfl)).trans w.hR
    have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hrow i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul,w.hR,hrot] at hsum
    omega
  have h3 : scopeAfterPureNumericRoster1858 8 10 17 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 8 10 17 := by unfold firstAxis447Hit1858; decide +kernel
  exact ⟨hs,⟨h3,hC _,h4n⟩,hC _⟩

#print axioms first_axis_81017_p37_live1949
#print axioms first_axis_81017_p4_live1949
end RectangularH3.Backwards107
