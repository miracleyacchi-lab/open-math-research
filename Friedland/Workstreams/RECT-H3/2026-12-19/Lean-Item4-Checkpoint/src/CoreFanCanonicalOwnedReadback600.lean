import CoreFanHigherPinnedRational572Canonical
import CoreFanPinnedRestoredReadback587

namespace RectangularH3.FortyEight.SmallWide
open Matrix
noncomputable section

/-- The private column of the original higher record is literally the
same owned cell of the restored physical chart after reindexing. -/
theorem canonical_owned_private_read600 {m s d r E : ℕ}
    (hm : 0<m) (a : HigherUpperRows354 m ≃ Fin (2*m+1))
    (b : Fin r ⊕ Fin E ≃ HigherFirst432 (2*m+1) s × HigherSecond432 (m+2) d)
    (M : Matrix (Fin E) (Fin r ⊕ Fin E) ℂ) (i : Fin (m+2))
    (o : Fin E) (j : Fin (d+1)) :
    M o (b.symm (higherOwnedCell574 (higherMark369 hm a (higherMarkedIndex377 m))
      (.inr (i,j) : PhysicalMixedCell387 (higherMark369 hm a (higherMarkedIndex377 m)) s (d+1)))) =
    M o (b.symm (.inl (a (higherMarkedRow365 (higherMarkedIndex377 m i))),.inr j)) := rfl

#print axioms canonical_owned_private_read600
end
end RectangularH3.FortyEight.SmallWide
