import PairedCatalogRaw189

namespace RectangularH3.SmallWide.Paired186
variable {a b r n w : ℕ} {M W T : Fin a → ℕ}
  {next : Equiv.Perm (Fin a)}
  (C : CatalogRawBands b M next W T) (g : Fin a)
  (raw : Fin n → List (Option ℕ)) (third : Fin n → List ℕ) (hr : 0<r)
  (check : ∀ s, (raw s).length=w ∧ ((raw s).zip (third s)).all (C.checkCell g r)=true)
  (thirdLength : ∀ s, (third s).length=w)

include thirdLength in
theorem CatalogRawBands.tag_value (s : Fin n) (j : Fin w) :
    (C.tag g raw third hr check s j).map Fin.val = (raw s)[j.val]! := by
  have hj : j.val < ((raw s).zip (third s)).length := by
    rw [List.length_zip, (check s).1, thirdLength s, min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (check s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  let ht : j.val < (third s).length := Nat.lt_of_lt_of_eq j.isLt (thirdLength s).symm
  change C.checkCell g r (C.entry g raw third check s j, (third s)[j.val]'ht) = true at h
  rw [getElem!_pos (raw s) j.val (Nat.lt_of_lt_of_eq j.isLt (check s).1.symm)]
  change (C.tag g raw third hr check s j).map Fin.val = C.entry g raw third check s j
  unfold CatalogRawBands.tag
  generalize he : C.entry g raw third check s j = v at h ⊢
  cases v with
  | none => rfl
  | some k =>
    have hk : k < r ∧ C.rule g k ((third s)[j.val]'ht) := of_decide_eq_true h
    change some (k % r) = some k
    rw [Nat.mod_eq_of_lt hk.1]

include thirdLength in
theorem CatalogRawBands.tag_eq_of_readback
    (base : Fin n → Fin w → Option (Fin r))
    (hbase : ∀ s j, (base s j).map Fin.val = (raw s)[j.val]!)
    (s : Fin n) (j : Fin w) :
    C.tag g raw third hr check s j = base s j := by
  have h := (C.tag_value g raw third hr check thirdLength s j).trans (hbase s j).symm
  exact Option.map_injective (fun _ _ hv => Fin.ext hv) h

#print axioms CatalogRawBands.tag_value
#print axioms CatalogRawBands.tag_eq_of_readback
end RectangularH3.SmallWide.Paired186
