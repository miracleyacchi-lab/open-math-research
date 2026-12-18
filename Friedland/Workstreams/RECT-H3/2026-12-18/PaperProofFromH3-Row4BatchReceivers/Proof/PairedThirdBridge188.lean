import PairedIntervalThird187

namespace RectangularH3.SmallWide.Paired187

open RectangularH3.SmallWide.Paired186

variable {a c r k : ℕ} {M P : Fin a → ℕ} {next : Equiv.Perm (Fin a)}
  {g : Fin a}

def ThirdReceipt.slot (D : ThirdReceipt c M next g)
    (hpos : 0 < c - thirdDim M next g) (x : Fin r) : Fin (c - thirdDim M next g) :=
  ⟨D.rawSlot x.val % (c - thirdDim M next g), Nat.mod_lt _ hpos⟩

theorem ThirdReceipt.mark_fits (D : ThirdReceipt c M next g)
    (hc : ∀ i, D.check P r k i)
    (hpos : 0 < c - thirdDim M next g)
    (i : Fin (c - thirdDim M next g)) (j : Fin k) :
    D.slot hpos (D.mark hc i j) = i := by
  apply Fin.ext
  change D.rawSlot (D.mark hc i j).val % (c - thirdDim M next g) = i.val
  rw [(D.mark_facts hc i j).2.2, Nat.mod_eq_of_lt i.isLt]

theorem ThirdReceipt.mark_exterior (D : ThirdReceipt c M next g)
    (hc : ∀ i, D.check P r k i)
    (R : (Σ u, Fin (M u)) ≃ Fin r)
    (form : ∀ u (j : Fin (M u)), (R ⟨u,j⟩).val = P u + j.val)
    (i : Fin (c - thirdDim M next g)) (j : Fin k) :
    (R.symm (D.mark hc i j)).1 ≠ g ∧ (R.symm (D.mark hc i j)).1 ≠ next.symm g :=
  let h := D.mark_facts hc i j
  ⟨outside_interval R form g _ h.1, outside_interval R form (next.symm g) _ h.2.1⟩

#print axioms ThirdReceipt.mark_fits
#print axioms ThirdReceipt.mark_exterior

end RectangularH3.SmallWide.Paired187
