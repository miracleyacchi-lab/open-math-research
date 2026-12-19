import CoreFanShortMarkSelection364

namespace RectangularH3.FortyEight.SmallWide

/-- Restrict the existing low projection witness to any shorter list
of actual selected marks, with the selected own mark omitted. -/
theorem fan_weighted_short_second426 {K N T I : Type*}
    [Field K] [AddCommGroup N] [Module K N] [Fintype T] [Fintype I]
    [DecidableEq T] [DecidableEq I]
    (t : T ↪ I) (f : I → N) (i : T) (k : ℕ)
    (hk : k ≤ Fintype.card {j : I // j≠t i})
    (ht : Fintype.card {j : T // j≠i} ≤ k)
    (h : ∀ u : Fin k ↪ {j : I // j≠t i}, LinearIndependent K (fun j => f (u j).val)) :
    LinearIndependent K (fun j : {j : T // j≠i} => f (t j.val)) := by
  let e : {j : T // j≠i} ↪ {j : I // j≠t i} :=
    ⟨fun j => ⟨t j.val,fun h' => j.property (t.injective h')⟩,
      fun j l h' => Subtype.ext (t.injective (congrArg Subtype.val h'))⟩
  exact fan_independent_of_short_actual_selection364 (fun j => f j.val) k hk h e ht

#print axioms fan_weighted_short_second426
end RectangularH3.FortyEight.SmallWide
