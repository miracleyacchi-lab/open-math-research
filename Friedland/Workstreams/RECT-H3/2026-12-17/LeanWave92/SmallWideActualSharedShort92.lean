import SmallWideSharedShortPool92

namespace RectangularH3.SmallWide
open Matrix
open scoped Matrix BigOperators
variable {K J V S H : Type*} [Field K] [Infinite K] [Fintype J]
  [Fintype S] [DecidableEq J]

/-- Multiple actual selected labels, with their own coefficient planes,
can be specialized simultaneously on shared middle columns. Only the
third coordinate slots must be distinct. The physical labels are not copied. -/
theorem actual_shared_short_pool92
    (D : S → Type*) [∀ s,Fintype (D s)] [∀ s,DecidableEq (D s)]
    (t : J → K) (ht : Function.Injective t) (lab : S ↪ J)
    (w : ∀ s, D s → J → K) (hw : ∀ s, LinearIndependent K (w s))
    (hz : ∀ s k, ∑ j, w s k j = 0)
    (third : S ↪ H) (slot : ∀ s, Option (D s) ↪ V) :
    ∃ Y : Matrix J V K, LinearIndependent K
      (sharedPoolRows92 (fun s => Option (D s)) third
        (fun s => Matrix.of (linearVelocityRows91 t (w s) (lab s))*Y)) := by
  exact shared_short_pool92 (fun s => Option (D s))
    (fun s => Matrix.of (linearVelocityRows91 t (w s) (lab s))) third slot
    (fun s => linearVelocityRows_independent91 t ht (w s) (hw s) (hz s) (lab s))

#print axioms actual_shared_short_pool92
end RectangularH3.SmallWide
