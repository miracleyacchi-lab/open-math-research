import Centered157OrderedGuard1352

namespace RectangularH3.Backwards107.Centered157Native1352

/-- Exact ordered survival, with the original semantics of PointAfterHit.
A rank break supplies every ancestor cap; the exact Hit predicates
remain unchanged and no relation between their ranges is assumed. -/
theorem original_ordered_survival_iff1419 (P : PointScope) (hits : List PointScope) :
    (PointCuts P hits 25 76 157 ∧ PointCap (PointCuts P hits) 25 76 157) ↔
      P 25 76 157 ∧ ∀ H ∈ hits, ¬ H 25 76 157 := by
  induction hits generalizing P with
  | nil =>
      exact ⟨fun h => ⟨h.1,fun H hh => False.elim (List.not_mem_nil hh)⟩,
        fun h => ⟨h.1,absolute_cap1352 _⟩⟩
  | cons H hits ih =>
      rw [show
        (PointCuts P (H::hits) 25 76 157 ∧ PointCap (PointCuts P (H::hits)) 25 76 157) ↔
          PointAfterHit P H 25 76 157 ∧ ∀ G ∈ hits, ¬ G 25 76 157 from ih _]
      constructor
      · rintro ⟨⟨hp,_,hh⟩,ht⟩
        exact ⟨hp,fun G hm => (List.mem_cons.mp hm).elim (by rintro rfl; exact hh) (ht G)⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,absolute_cap1352 _,hs H (List.mem_cons_self)⟩,
          fun G hm => hs G (List.mem_cons_of_mem _ hm)⟩

/-- If any one actual ancestor rejects this point, no later Scope can
hold. This is the reverse direction needed to count a real exclusion. -/
theorem original_ancestor_cut_excludes1419 {P : PointScope} {hits : List PointScope}
    {H : PointScope} (hh : H ∈ hits) (hH : H 25 76 157) :
    ¬ PointCuts P hits 25 76 157 := by
  intro h
  exact ((original_ordered_survival_iff1419 P hits).mp ⟨h,absolute_cap1352 _⟩).2 H hh hH

/-- Child Cap is not a substitute for the ancestor Cap on a plateau.
At (13,36,359) removing only the successor gives the smaller scope Cap
vacuously, but the original Cap fails and the true afterHit excludes it. -/
theorem cap_cannot_replace_ancestor1419 :
    let P : PointScope := fun _ _ _ => True
    let H : PointScope := fun _ _ c => c=360
    let naive : PointScope := fun a b c => P a b c ∧ ¬ H a b c
    P 13 36 359 ∧ ¬ H 13 36 359 ∧ PointCap naive 13 36 359 ∧
      ¬ PointCap P 13 36 359 ∧ ¬ PointAfterHit P H 13 36 359 := by
  dsimp only
  have hn : ¬ PointCap (fun _ _ _ => True) 13 36 359 := by
    intro h
    exact h (by decide) trivial (by decide +kernel)
  exact ⟨trivial,by decide,(fun _ h => (h.2 rfl).elim),hn,fun h => hn h.2.1⟩

end RectangularH3.Backwards107.Centered157Native1352
