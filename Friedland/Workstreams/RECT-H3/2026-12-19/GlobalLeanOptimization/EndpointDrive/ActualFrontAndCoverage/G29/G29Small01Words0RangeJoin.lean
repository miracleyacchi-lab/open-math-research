import G29Small01Words0Exec
namespace RectangularH3.External.G29.Small01.Bank0

theorem checked_word_range_join (lo n m : Nat)
    (ha : checkWordRange lo n = true) (hb : checkWordRange (lo+n) m = true) :
    checkWordRange lo (n+m) = true := by
  unfold checkWordRange at *
  rw [List.range_add,List.all_append,List.all_map]
  apply Bool.and_eq_true_iff.mpr
  exact ⟨ha,by simpa only [Function.comp_apply,Nat.add_assoc] using hb⟩

#print axioms checked_word_range_join
end RectangularH3.External.G29.Small01.Bank0
