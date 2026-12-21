import X2RawCoordinateRelabel0113
import X2GuardedRelativeRank0113
import Mathlib.Logic.Equiv.Fintype

namespace RectangularH3.X2

open MvPolynomial RectangularH3.Contact

variable {R ι V : Type*} [Field R] [AddCommGroup V] [Module R V]

def slopeDiagonal0113 (s : ι → R) (anchor : R) : ι → R :=
  fun l => (s l-anchor)⁻¹

/-- The two real paper diagonals and both coefficient subspaces transform
together. In particular a fixed receiver projection may be composed into Y.
The output includes the preservation of the labeled denominator conditions. -/
theorem two_slope_receiver_covariance_0113 (σ : Equiv.Perm ι)
    (Y : (ι → R) →ₗ[R] V) (s : ι → R) (s₀ sStar : R)
    (W W' : Submodule R (ι → R)) (hs : Function.Injective s)
    (h₀ : ∀ l, s l ≠ s₀) (hStar : ∀ l, s l ≠ sStar) :
    let sr := s ∘ σ.symm
    let E := (coordRelabel (K:=R) σ).toLinearMap
    let Yr := relabeledBasis σ Y
    Function.Injective sr ∧ (∀ l, sr l ≠ s₀) ∧ (∀ l, sr l ≠ sStar) ∧
      (W.map E).map Yr = W.map Y ∧
      ((W.map E).map (coordinateDiagonal (slopeDiagonal0113 sr s₀))).map Yr =
        (W.map (coordinateDiagonal (slopeDiagonal0113 s s₀))).map Y ∧
      ((W'.map E).map (coordinateDiagonal (slopeDiagonal0113 sr sStar))).map Yr =
        (W'.map (coordinateDiagonal (slopeDiagonal0113 s sStar))).map Y := by
  exact ⟨hs.comp σ.symm.injective,fun l => h₀ (σ.symm l),fun l => hStar (σ.symm l),
    relabeled_three_receiver_images_0113 σ Y
      (slopeDiagonal0113 s s₀) (slopeDiagonal0113 s sStar) W W'⟩

/-- The permutation group is taken separately on the basic labels of
each original owner; no special or nonbasic label is moved by this choice. -/
theorem original_group_label_permutations_0113 {U : Type*} {L : U → Type*}
    (s t : ∀ u,Finset (L u)) (h : ∀ u,(s u).card=(t u).card) :
    ∃ σ : ∀ u,Equiv.Perm (L u), ∀ u, (s u).map (σ u).toEmbedding=t u := by
  classical
  choose σ hσ using fun u => Equiv.Perm.exists_map_finset_eq (s u) (t u) (h u)
  exact ⟨σ,hσ⟩

/-- Given verified transport of the actual polynomial family along the
original group permutations (on the valid raw domain), one common point
has all the required dimension increments indexed only by counts. -/
theorem x2_actual_labels_relative_open_0113
    {σ T U : Type*} [Infinite R] [Fintype T] {L : U → Type*}
    {I J : T → Type*} [∀ t,Fintype (I t)] [∀ t,Fintype (J t)]
    (base : T) (selected : T → ∀ u,Finset (L u))
    (M : ∀ t, Matrix (I t) (J t) (MvPolynomial σ R))
    (Guard : (σ → R) → Prop) (hGuard : Generic Guard)
    (hActual : ∀ i j (π : ∀ u, Equiv.Perm (L u)),
      (∀ u,(selected i u).map (π u).toEmbedding=selected j u) →
      ∀ x : σ → R, Guard x →
      ∃ y : σ → R, Guard y ∧ ((M i).map (eval x)).rank=((M j).map (eval y)).rank) :
    ∃ δ : T → ℕ, (∀ i j, (∀ u,(selected i u).card=(selected j u).card) → δ i=δ j) ∧
      ∃ x : σ → R, Guard x ∧
        ∀ i, ((M i).map (eval x)).rank - ((M base).map (eval x)).rank = δ i := by
  let cnt (i : T) (u : U) := (selected i u).card
  have hc (i j : T) (h : cnt i=cnt j) (x : σ → R) (hg : Guard x) :
      ∃ y : σ → R, Guard y ∧ ((M i).map (eval x)).rank=((M j).map (eval y)).rank := by
    obtain ⟨π,hπ⟩ := original_group_label_permutations_0113 (selected i) (selected j) (congrFun h)
    exact hActual i j π hπ x hg
  obtain ⟨δ,hδ,hx⟩ := generic_relative_rank_on_guard_0113 base cnt M Guard hGuard hc
  exact ⟨δ,fun i j h => hδ i j (funext h),hx.nonempty⟩

#print axioms two_slope_receiver_covariance_0113
#print axioms x2_actual_labels_relative_open_0113
end RectangularH3.X2
