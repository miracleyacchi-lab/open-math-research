import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107

theorem rank_top_foldl_scope_iff0258 {a b c r : Nat}
    (hs : Strict a b c) (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) (P : Scope) (hits : List Scope) :
    (hits.foldl afterHit P) a b c ↔ P a b c ∧ ∀ hit ∈ hits, ¬hit a b c := by
  induction hits generalizing P with
  | nil => simp
  | cons hit rest ih =>
    change (rest.foldl afterHit (afterHit P hit)) a b c ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨hp,_,hneg⟩,hrest⟩
      refine ⟨hp,?_⟩
      intro h hh
      rcases List.mem_cons.mp hh with he | hmem
      · subst h; exact hneg
      · exact hrest h hmem
    · rintro ⟨hp,hrest⟩
      exact ⟨⟨hp,rank_top_cap_any0225 hs hr hE hc htop P,
        hrest hit List.mem_cons_self⟩,fun h hh => hrest h (List.mem_cons_of_mem _ hh)⟩

#print axioms rank_top_foldl_scope_iff0258
end RectangularH3.Backwards107
