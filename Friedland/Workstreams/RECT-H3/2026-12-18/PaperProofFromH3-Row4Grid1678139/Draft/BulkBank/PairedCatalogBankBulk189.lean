import PairedCatalogBankArithmetic189

namespace RectangularH3.SmallWide.Split186
/-- Canonical tags in the same four-block order as `bankCanonicalIndex`.
The list is built once per seat, not reconstructed inside dependent enumeration. -/
def bankCanonicalTags (X : BankSpec) : List (Option ℕ) :=
  (X.units.map (fun j => some (X.donorStart+j)) ++
    List.replicate X.survivors.length none) ++
  (X.outside.map some ++ X.reserved.map (fun j => some (X.successorStart+j)))

theorem bankCanonicalTags_length (X : BankSpec) :
    (bankCanonicalTags X).length =
      (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length) := by
  simp only [bankCanonicalTags,List.length_append,List.length_map,List.length_replicate]

theorem bankCanonicalIndex_lt_tags {X : BankSpec} (u : BankIndex X) :
    bankCanonicalIndex u < (bankCanonicalTags X).length := by
  rw [bankCanonicalTags_length]
  rcases u with (i|i)|(i|i) <;> have h := i.isLt <;> simp only [bankCanonicalIndex] <;> omega

theorem bankCanonicalTags_get {X : BankSpec} (u : BankIndex X) :
    (bankCanonicalTags X)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  rw [getElem!_pos (bankCanonicalTags X) (bankCanonicalIndex u) (bankCanonicalIndex_lt_tags u)]
  rcases u with (i|i)|(i|i)
  all_goals simp only [bankCanonicalIndex,bankCanonicalTag,bankCanonicalTags]
  · rw [List.getElem_append_left (by
        simp only [List.length_append,List.length_map,List.length_replicate]
        exact Nat.lt_add_right _ i.isLt),
      List.getElem_append_left (by simpa only [List.length_map] using i.isLt), List.getElem_map,
      getElem!_pos X.units i.val i.isLt]
  · rw [List.getElem_append_left (by
        simp only [List.length_append,List.length_map,List.length_replicate]
        exact Nat.add_lt_add_left i.isLt _),
      List.getElem_append_right (by simp)]
    simp only [List.length_map,Nat.add_sub_cancel_left,List.getElem_replicate]
  · rw [List.getElem_append_right (by simp)]
    simp only [List.length_append,List.length_map,List.length_replicate,Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simpa only [List.length_map] using i.isLt),
      List.getElem_map,getElem!_pos X.outside i.val i.isLt]
  · rw [List.getElem_append_right (by simp)]
    simp only [List.length_append,List.length_map,List.length_replicate,Nat.add_sub_cancel_left]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map,Nat.add_sub_cancel_left,List.getElem_map,
      getElem!_pos X.reserved i.val i.isLt]

/-- A kernel-checked equality on two finite lists replaces one checked
dependent universal proposition per bank seat. -/
theorem bankTag_of_bulk {X : BankSpec} (raw : ℕ → Option ℕ) (receipt : List ℕ)
    (check : receipt.map raw = bankCanonicalTags X) (u : BankIndex X) :
    raw receipt[bankCanonicalIndex u]! = bankCanonicalTag u := by
  have hi : bankCanonicalIndex u < receipt.length := by
    have h := bankCanonicalIndex_lt_tags u
    rw [← check,List.length_map] at h
    exact h
  have hm : bankCanonicalIndex u < (receipt.map raw).length := by simpa using hi
  rw [← bankCanonicalTags_get u,← check,getElem!_pos (receipt.map raw) (bankCanonicalIndex u) hm,List.getElem_map,
    getElem!_pos receipt (bankCanonicalIndex u) hi]

#print axioms bankTag_of_bulk
end RectangularH3.SmallWide.Split186
