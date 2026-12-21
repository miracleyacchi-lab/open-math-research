import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.Backwards107

private theorem afterHit_cap1015 {P u : Scope} {a b c : Nat}
    (h : afterHit P u a b c) : Cap (afterHit P u) a b c :=
  fun hu hn => h.2.1 hu hn.1

/-- Aggregating two exclusions does not relax the endpoint test or require
a fresh plateau computation. The first Cap already implies the second. -/
theorem afterHit_factor_1015 (P u v : Scope) :
    afterHit (afterHit P u) v =
      afterHit P (fun a b c => u a b c ∨ v a b c) := by
  funext a b c
  apply propext
  constructor
  · rintro ⟨⟨hp,hc,hu⟩,_,hv⟩
    exact ⟨hp, hc, fun hh => hh.elim hu hv⟩
  · rintro ⟨hp,hc,hn⟩
    have h : afterHit P u a b c := ⟨hp,hc,fun hh => hn (Or.inl hh)⟩
    exact ⟨h,afterHit_cap1015 h,fun hh => hn (Or.inr hh)⟩

theorem afterHit_swap_1015 (P u v : Scope) :
    afterHit (afterHit P u) v = afterHit (afterHit P v) u := by
  rw [afterHit_factor_1015, afterHit_factor_1015]
  congr 1
  funext a b c
  exact propext or_comm

theorem afterHit_absorb_1015 (P u v : Scope)
    (sub : ∀ a b c, u a b c → v a b c) :
    afterHit (afterHit P u) v = afterHit P v := by
  rw [afterHit_factor_1015]
  congr 1
  funext a b c
  exact propext ⟨fun h => h.elim (sub a b c) id, Or.inr⟩

/-- The logical stage depends only on the previous root statement and
its new witness, not on the modules constructing them. -/
theorem official_add_valid_1015 {P u : Scope}
    (root : H3Exact ↔ Ends P) (proof : Valid u) :
    H3Exact ↔ Ends (afterHit P u) :=
  root.trans ((all_iff_ends.symm.trans (afterHit_iff proof)).trans all_iff_ends)

theorem official_add_aggregated_valid_1015 {P u v : Scope}
    (root : H3Exact ↔ Ends P) (hu : Valid u) (hv : Valid v) :
    H3Exact ↔ Ends (afterHit (afterHit P u) v) := by
  rw [afterHit_factor_1015]
  refine official_add_valid_1015 root ?_
  intro a b c hs hp
  exact hp.elim (hu hs) (hv hs)

#print axioms afterHit_factor_1015
#print axioms afterHit_swap_1015
#print axioms afterHit_absorb_1015
#print axioms official_add_valid_1015
#print axioms official_add_aggregated_valid_1015
end RectangularH3.Backwards107
