import DualMaskedPeriodBinary1140

namespace RectangularH3.MaskedPeriod1140

def canonicalB (r q : Nat) : Finset (Fin r) :=
  Finset.univ.filter (fun p => p.val < q)

def canonicalC (r q n l : Nat) : Finset (Fin r) :=
  Finset.univ.filter (fun p => p.val < l ∨ (q ≤ p.val ∧ p.val < q+n-l))

end RectangularH3.MaskedPeriod1140
