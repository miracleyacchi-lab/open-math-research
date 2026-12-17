import EarlySkeletonComplete64

namespace RectangularH3.EarlyTransport46

/-- Before the last sender, the cyclic next step is the ordinary successor. -/
theorem rotate_next_inside {n : ℕ} (i : Fin n) (hi : i.val+1<n) :
    finRotate n i = ⟨i.val+1,hi⟩ := by
  have : NeZero n := i.neZero
  have hOne : (1 : Fin n).val=1 := by
    rw [Fin.val_one',Nat.mod_eq_of_lt (show 1<n by omega)]
  apply Fin.ext
  rw [finRotate_apply,Fin.val_add,hOne,Nat.mod_eq_of_lt hi]

/-- The legal path keeps all own pairs and only the non-wrap second edges.
The last receiver therefore has no edge back to the first sender. -/
theorem physical_open_path {n a : ℕ} (hn : 4≤n) (ha : 8≤a) (hna : n≤a)
    (own : Fin n ↪ Fin a) :
    ∃ paired : Fin n ↪ Fin a,
      (∀ i, cyclicAllowed own (fullSuccessor own) i (paired i)) ∧
      (∀ (i : Fin n) (hi : i.val+1<n),
        cyclicAllowed own (fullSuccessor own) ⟨i.val+1,hi⟩ (paired i)) ∧
      ∃ leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a),
        ∀ g, cyclicAllowed own (fullSuccessor own) (leaves g).1 g.val := by
  obtain ⟨paired,hpair,leaves,hleaves⟩ := physical_skeleton hn ha hna own
  refine ⟨paired,fun i => (hpair i).1,?_,leaves,hleaves⟩
  intro i hi
  rw [← rotate_next_inside i hi]
  exact (hpair i).2

#print axioms rotate_next_inside
#print axioms physical_open_path
end RectangularH3.EarlyTransport46
