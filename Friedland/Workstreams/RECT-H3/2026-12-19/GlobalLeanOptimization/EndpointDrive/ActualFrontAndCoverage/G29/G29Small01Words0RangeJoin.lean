import G29Small01Words0Exec
namespace RectangularH3.External.G29.Small01.Bank0

theorem checked_word_range_join (lo n m : Nat)
    (ha : checkWordRange lo n = true) (hb : checkWordRange (lo+n) m = true) :
    checkWordRange lo (n+m) = true := by
  unfold checkWordRange at *
  rw [List.range_add,List.all_append,List.all_map]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨ha, List.all_eq_true.mpr ?_⟩
  intro k hk
  change (let i : Fin remain := Fin.ofNat remain (lo + (n+k))
    decide ((sortedNZ i).length ≤ 16 ∧ packedActual i = expectedPacked i)) = true
  have hh := List.all_eq_true.mp hb k hk
  simpa only [Nat.add_assoc] using hh

#print axioms checked_word_range_join
end RectangularH3.External.G29.Small01.Bank0
