import X2ActualBoxAddress1237
import X2ActualExchangeRanks0245
import X2OrdinaryFullFree0245

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I J : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- §8.51 counts the exceptional owner at the same K cutoff as each
ordinary owner. Its selected Y vectors need not span V; only their
whole-third columns together with the literal H0 must span V⊗H. The
inactive owners have zero actual eligible capacity. -/
theorem literal_X2_hall_all_K_cut1328
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (k : ℕ) (active : G → Bool) (f : (G → ℕ) → ℕ)
    (roster : Finset (rawBasic0134 (B:=B)))
    (hInactive : ∀ u, active u = false → ownerCounts0113 Sigma.fst roster u = 0)
    (hBudget : (∑ u : G, if active u then k else 0) ≤
      finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))))
    (hProfile : ∀ s, s⊆roster → literalAugProfile0245 A i j s = f (ownerCounts0113 Sigma.fst s))
    (hSat : ∀ u, active u=true → ∃ s : Finset (rawBasic0134 (B:=B)),
      s⊆roster ∧ (∀ l∈s,l.1=u) ∧ s.card=k ∧
      finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))) ≤ literalAugProfile0245 A i j s) :
    ∀ x, (∀ u,x u≤ownerCounts0113 Sigma.fst roster u) →
      min (finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))))
        (∑ u : G,x u) ≤ f x := by
  classical
  let p := ownerCounts0113 Sigma.fst roster
  let H0 := Submodule.span K (Set.range (A.core i j))
  have hK (u : G) (hu : active u=true) : k≤p u := by
    obtain ⟨r,hr,hrOwn,hrCard,_⟩ := hSat u hu
    rw [← hrCard]
    exact Finset.card_le_card (show r ⊆ roster.filter (fun l => l.1=u) from
      fun l hl => Finset.mem_filter.mpr ⟨hr hl,hrOwn l hl⟩)
  have hb : (∑ u : G, if active u then k else p u) ≤ finrank K ((I×J→K) ⧸ H0) := by
    convert hBudget using 1
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : active u=true
    · simp [hu]
    · have hv : active u=false := Bool.eq_false_iff.mpr hu
      simp only [hv,Bool.false_eq_true,if_false]
      exact hInactive u hv
  apply x1_rank_envelope_of_actual_exchanges0113 (𝕜:=K) (V:=I×J→K) active p k
    (finrank K ((I×J→K) ⧸ H0)) (finrank K H0) f hK hb
  · intro x hx u hu hk
    obtain ⟨t,ht,hxt⟩ := actual_subset_with_counts1237 roster x hx
    obtain ⟨s,hs,hsOwn,hsCard,hS⟩ := hSat u hu
    let T := t.filter (fun l => l.1=u)
    have hcap : s.card ≤ T.card := by
      change s.card ≤ ownerCounts0113 Sigma.fst t u
      rwa [hsCard,hxt]
    obtain ⟨r,hr,hcard⟩ := Finset.exists_subset_card_eq hcap
    have hrt : r⊆t := hr.trans (Finset.filter_subset _ _)
    have hrOwn : ∀ l∈r,l.1=u := fun l hl => (Finset.mem_filter.mp (hr hl)).2
    have hc : ownerCounts0113 Sigma.fst s = ownerCounts0113 Sigma.fst r := by
      funext v
      change (s.filter (fun l => l.1=v)).card = (r.filter (fun l => l.1=v)).card
      by_cases hv : v=u
      · subst v
        rw [Finset.filter_true_of_mem hsOwn, Finset.filter_true_of_mem hrOwn,hcard]
      · have emp (b : Finset (rawBasic0134 (B:=B))) (he : ∀ l∈b,l.1=u) :
            b.filter (fun l => l.1=v) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro l hl
          obtain ⟨hm,he'⟩ := Finset.mem_filter.mp hl
          exact hv (he'.symm.trans (he l hm))
        rw [emp s hsOwn,emp r hrOwn]
    have hsr : literalAugProfile0245 A i j s = literalAugProfile0245 A i j r :=
      (hProfile s hs).trans ((congrArg f hc).trans (hProfile r (hrt.trans ht)).symm)
    have hmono : literalAugProfile0245 A i j r ≤ literalAugProfile0245 A i j t := by
      rw [literal_profile_quotient_read0245,literal_profile_quotient_read0245]
      exact Submodule.finrank_mono (Finset.sup_mono hrt)
    simpa only [hProfile t ht,hxt] using hS.trans (hsr.le.trans hmono)
  · intro x hx
    have hz (u : G) : x u=0 := by
      rcases hx u with h | ⟨hu,h⟩
      · exact h
      · exact h.trans (hInactive u hu)
    simp only [hz, Finset.sum_const_zero, Nat.zero_le]
  · intro x hx u a ha
    apply literal_rank_exchange0245 A i j roster f hProfile x u a
    intro v
    by_cases hv : v=u
    · subst v
      rw [Function.update_self]
      have ht : (if active u then k else p u)≤p u := by
        by_cases ho : active u=true
        · simpa [ho] using hK u ho
        · simp [ho]
      exact (Nat.succ_le_of_lt ha).trans ht
    · rw [Function.update_of_ne hv]
      change x v≤p v
      apply (hx v).trans
      by_cases ho : active v=true
      · simpa [ho] using hK v ho
      · simp [ho]

#print axioms literal_X2_hall_all_K_cut1328
end RectangularH3.X2
