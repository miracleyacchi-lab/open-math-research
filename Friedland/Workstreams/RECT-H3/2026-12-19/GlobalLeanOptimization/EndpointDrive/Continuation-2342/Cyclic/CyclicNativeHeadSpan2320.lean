import CyclicNativeHeadKernel2342
import CyclicPivotSpan2342

namespace RectangularH3.G29OneTarget
theorem physical_seed_head_closes2320 (t : RawYZ2320 → ℂ) (ht : G29RawFrame2320 t)
    (S : Submodule ℂ (TensorIndex 25 47 75 → ℂ))
    (hY : ∀ g j z, pureCyclic2258 (rowDirection2320 g) (yBank2320 t g j) z ∈ S)
    (hOwn : ∀ g y j, pureCyclic2258 (rowDirection2320 g) y (zBank2320 t g j) ∈ S)
    (hPrev : ∀ g j u, pureCyclic2258 (rowDirection2320 g)
      (yBank2320 t (ownerPrev2320 g) j) (zBank2320 t (ownerPrev2320 g) u) ∈ S) :
    (g29NativeQuotient2320 t).ker ≤ S :=
  physical_seed_head_closes_of_span2342 t (own_prev_y_union_spans2320 t ht) S hY hOwn hPrev
#print axioms physical_seed_head_closes2320
end RectangularH3.G29OneTarget
