import X2GenericRankOrbits0113

/-! The original group permutation need only be justified on the honest
domain of the rational chart. The polynomial maxima can be obtained on
that domain: intersect the nonempty denominator open with the rank
witness open. Compare at those points, never at a pole. -/
namespace RectangularH3.X2

open MvPolynomial RectangularH3.Contact

theorem generic_relative_rank_on_guard_0113
    {R σ T Cnt : Type*} [Field R] [Infinite R] [Fintype T]
    {I J : T → Type*} [∀ t,Fintype (I t)] [∀ t,Fintype (J t)]
    (base : T) (cnt : T → Cnt)
    (M : ∀ t, Matrix (I t) (J t) (MvPolynomial σ R))
    (Guard : (σ → R) → Prop) (hGuard : Generic Guard)
    (hCov : ∀ i j, cnt i=cnt j → ∀ x : σ → R, Guard x →
      ∃ y : σ → R, Guard y ∧ ((M i).map (eval x)).rank=((M j).map (eval y)).rank) :
    ∃ δ : T → ℕ, (∀ i j, cnt i=cnt j → δ i=δ j) ∧
      Generic (fun x => Guard x ∧
        ∀ i, ((M i).map (eval x)).rank - ((M base).map (eval x)).rank = δ i) := by
  classical
  choose x₀ hmax using fun i => rank_attains_max_0113 (M i)
  let r (i : T) := ((M i).map (eval (x₀ i))).rank
  have hG (i : T) : Generic (fun x => ((M i).map (eval x)).rank=r i) :=
    (generic_rank_at_least_witness_0113 (M i) (x₀ i)).mono fun x h =>
      le_antisymm (hmax i x) h
  have hle (i j : T) (hij : cnt i=cnt j) : r i≤r j := by
    obtain ⟨x,hgx,hx⟩ := (hGuard.and (hG i)).nonempty
    obtain ⟨y,_,hy⟩ := hCov i j hij x hgx
    exact hx.ge.trans (hy.le.trans (hmax j y))
  let δ (i : T) := r i - r base
  refine ⟨δ,fun i j h => congrArg (fun n => n-r base) (le_antisymm (hle i j h) (hle j i h.symm)),?_⟩
  exact (hGuard.and (generic_forall hG)).mono fun _ h =>
    ⟨h.1,fun i => congrArg₂ Nat.sub (h.2 i) (h.2 base)⟩

#print axioms generic_relative_rank_on_guard_0113
end RectangularH3.X2
