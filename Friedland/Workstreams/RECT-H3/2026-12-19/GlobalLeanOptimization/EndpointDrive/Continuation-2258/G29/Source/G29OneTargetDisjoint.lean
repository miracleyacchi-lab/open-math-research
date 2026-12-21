import G29OneTargetLocal

namespace RectangularH3.G29OneTarget
open scoped BigOperators

/-- Each group used at one receiving coordinate has different original
label support. The joint coefficient map is injective before applying PgY.
Inputs are independent coefficient packages, not independent physical
choices of Y. -/
theorem disjoint_packages_injective {R I J : Type*}
    [Semiring R] [Fintype I]
    {K : I → Type*}
    (S : I → Set J) (v : ∀ i, K i → (J → R))
    (hs : ∀ i p j, j ∉ S i → v i p j = 0)
    (hd : Pairwise fun i k => Disjoint (S i) (S k))
    (hi : ∀ i, Function.Injective (v i)) :
    Function.Injective (fun w : ∀ i, K i => fun j => ∑ i, v i (w i) j) := by
  classical
  intro a b hab
  funext i
  apply hi i
  funext j
  by_cases hij : j ∈ S i
  · have iso (w : ∀ i, K i) : (∑ k, v k (w k) j) = v i (w i) j := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        apply hs
        intro hkj
        exact Set.disjoint_left.mp (hd hki.symm) hij hkj
      · simp
    have hj := congrFun hab j
    change (∑ k, v k (a k) j) = ∑ k, v k (b k) j at hj
    rwa [iso a, iso b] at hj
  · rw [hs i _ j hij, hs i _ j hij]

#print axioms disjoint_packages_injective
end RectangularH3.G29OneTarget
