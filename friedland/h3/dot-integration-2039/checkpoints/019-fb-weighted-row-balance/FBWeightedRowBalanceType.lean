import FBWeightedRowBalance
open scoped BigOperators
open RectangularH3.DotFBWeighted
example {I J : Type*} [Fintype I] [Fintype J] (w : I → J → ℕ) (d : ℕ)
    (hw : ∀ i x, w i x ≤ d) :
    ∃ p : I → Equiv.Perm J, ∀ x y, (∑ i, w i (p i x)) ≤ (∑ i, w i (p i y)) + d :=
  exists_balanced w d hw
example {I J : Type*} [Fintype I] [Fintype J] (w : I → J → ℕ) (d T : ℕ)
    (hd : 1 ≤ d) (hJ : 1 ≤ Fintype.card J) (hw : ∀ i x, w i x ≤ d)
    (budget : Fintype.card J * T + (Fintype.card J - 1) * (d - 1) ≤ ∑ i, ∑ x, w i x) :
    ∃ p : I → Equiv.Perm J, ∀ x, T ≤ ∑ i, w i (p i x) :=
  exists_floor w d T hd hJ hw budget
#check @exists_balanced
#check @exists_floor
#print axioms exists_balanced
#print axioms exists_floor
