import X2ActualBoxAddress1237
import X2ActualExchangeRanks0245
import X2HallOrdinaryOneWitness1237

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I J : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- X.2's all-subsets envelope on one actual receiver, using the physical
K-column projected witnesses and only the exceptional full-owner lower
bound. Owners outside the actual roster have capacity zero. -/
theorem literal_X2_envelope_one_minor1300
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (k : ℕ) (ordinary : G→Bool) (f : (G→ℕ)→ℕ)
    (roster : Finset (rawBasic0134 (B:=B)))
    (hExcluded : ∀ u,u≠j → ordinary u=false → ownerCounts0113 Sigma.fst roster u=0)
    (hBudget : (∑ u : G, if ordinary u then k else ownerCounts0113 Sigma.fst roster u) ≤
      finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))))
    (hProfile : ∀ s,s⊆roster → literalAugProfile0245 A i j s = f (ownerCounts0113 Sigma.fst s))
    (hOrd : ∀ u,ordinary u=true → ∃ s : Finset (rawBasic0134 (B:=B)),
      s⊆roster ∧ (∀ l∈s, l.1=u) ∧ s.card=k ∧
      Function.Surjective (Fintype.linearCombination K (fun l : s => A.freeBasicY l)))
    (hEx : ∀ s : Finset (rawBasic0134 (B:=B)),s⊆roster →
      (∀ l∈s,l.1=j) → s.card=ownerCounts0113 Sigma.fst roster j →
      s.card≤literalAugProfile0245 A i j s) :
    ∀ x, (∀ u,x u≤ownerCounts0113 Sigma.fst roster u) →
      min (finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))))
        (∑ u : G,x u) ≤ f x := by
  classical
  let p := ownerCounts0113 Sigma.fst roster
  let H0 := Submodule.span K (Set.range (A.core i j))
  have hK (u : G) (hu : ordinary u=true) : k≤p u := by
    obtain ⟨r,hr,hrOwn,hrCard,_⟩ := hOrd u hu
    rw [← hrCard]
    exact Finset.card_le_card (show r ⊆ roster.filter (fun l => l.1=u) from
      fun l hl => Finset.mem_filter.mpr ⟨hr hl,hrOwn l hl⟩)
  apply x1_rank_envelope_of_actual_exchanges0113 (𝕜:=K) (V:=I×J→K) ordinary p k
    (finrank K ((I×J→K) ⧸ H0)) (finrank K H0) f hK hBudget
  · intro x hx u hu hk
    obtain ⟨s,hs,hxs⟩ := actual_subset_with_counts1237 roster x hx
    obtain ⟨r,hr,hrOwn,hrCard,hrSpans⟩ := hOrd u hu
    have hcap : r.card ≤ ownerCounts0113 Sigma.fst s u := by rwa [hrCard,hxs]
    have hP (b : Finset (rawBasic0134 (B:=B))) (hb : b⊆roster) :
        (literalAugProfile0245 A i j b : ℤ) =
          (f (ownerCounts0113 Sigma.fst b) : ℤ) := by rw [hProfile b hb]
    have h := literal_hall_ordinary_face_of_one1237 A i j u roster r s
      hr hs hrOwn hcap (fun z => (f z : ℤ)) hP hrSpans
    rwa [hProfile s hs,hxs] at h
  · intro x hx
    have hle (u : G) : x u≤p u := by
      rcases hx u with h | ⟨_,h⟩
      · rw [h]; exact Nat.zero_le _
      · rw [h]
    have hzero (u : G) (hu : u≠j) : x u=0 := by
      rcases hx u with h | ⟨ho,hp⟩
      · exact h
      · exact hp.trans (hExcluded u hu ho)
    obtain ⟨s,hs,hxs⟩ := actual_subset_with_counts1237 roster x hle
    have howner (l) (hl : l∈s) : l.1=j := by
      by_contra hn
      have ho : 0<ownerCounts0113 Sigma.fst s l.1 :=
        Finset.card_pos.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,rfl⟩⟩
      rw [hxs,hzero l.1 hn] at ho
      exact Nat.lt_irrefl 0 ho
    have hcard : s.card=x j := by
      have hp : s.filter (fun l => l.1=j)=s := Finset.filter_true_of_mem howner
      have he : (s.filter (fun l => l.1=j)).card=x j :=
        congrFun hxs j
      rwa [hp] at he
    have hsum : (∑ u : G,x u)=x j := by
      apply Finset.sum_eq_single j
      · intro v _ hv
        exact hzero v hv
      · simp
    rw [hsum]
    rcases hx j with hj | ⟨_,hj⟩
    · rw [hj]
      exact Nat.zero_le _
    · have he := hEx s hs howner (hcard.trans hj)
      rwa [hcard,hProfile s hs,hxs] at he
  · intro x hx u a ha
    apply literal_rank_exchange0245 A i j roster f hProfile x u a
    intro v
    by_cases hv : v=u
    · subst v
      rw [Function.update_self]
      have ht : (if ordinary u then k else p u)≤p u := by
        by_cases ho : ordinary u=true
        · simpa [ho] using hK u ho
        · simp [ho]
      exact (Nat.succ_le_of_lt ha).trans ht
    · rw [Function.update_of_ne hv]
      change x v ≤ p v
      apply (hx v).trans
      by_cases ho : ordinary v=true
      · simpa [ho] using hK v ho
      · simp [ho]

#print axioms literal_X2_envelope_one_minor1300
end RectangularH3.X2
