import ResearchVerification.Friedland.RectH2.GenericRankOpen
import ResearchVerification.Friedland.RectH2.DiagonalCompletion
import ResearchVerification.Friedland.RectH2.RightChartPermutation

/-! Original 206ad431 §3.2 and 2c864453 §5: identify each support
intersection dimension by the rank of an actual masked column map,
then minimize all support dimensions simultaneously. The open and
transport hypotheses in the last theorem must still be supplied by
the genuine polynomial right chart; no independent entries are used. -/
namespace ResearchVerification.Friedland.RectH2.SupportRankBridge

open Module Matrix MvPolynomial
variable {I W E P J : Type}
variable [AddCommGroup E] [Module ℂ E]

/-- Zero out the allowed support, and retain exactly the columns
which must vanish. The target has the same finite type for every S. -/
noncomputable def outsideMap (C₀ : I → E →ₗ[ℂ] (W → ℂ)) (S : Finset I) :
    E →ₗ[ℂ] (I × W → ℂ) := by
  classical
  exact {
    toFun := fun v i => if i.1 ∈ S then 0 else C₀ i.1 v i.2
    map_add' := by
      intro v w
      funext i
      by_cases hi : i.1 ∈ S <;> simp [hi]
    map_smul' := by
      intro c v
      funext i
      by_cases hi : i.1 ∈ S <;> simp [hi] }

theorem outside_ker (C₀ : I → E →ₗ[ℂ] (W → ℂ)) (S : Finset I) :
    LinearMap.ker (outsideMap C₀ S) = SupportDimension.supported C₀ S := by
  classical
  ext v
  rw [LinearMap.mem_ker]
  change (outsideMap C₀ S) v = 0 ↔ ∀ i, i ∉ S → C₀ i v=0
  constructor
  · intro h i hi
    funext w
    have H := congrFun h (i,w)
    simpa [outsideMap,hi] using H
  · intro h
    funext q
    by_cases hq : q.1 ∈ S
    · simp [outsideMap,hq]
    · simp [outsideMap,hq,h q.1 hq]

section Rank
variable [FiniteDimensional ℂ E] [Fintype I] [Fintype W]
  [DecidableEq I] [DecidableEq W] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq W] in
/-- Rank-nullity on the original residual space, not on an
unconstrained array. The chosen basis is held fixed. -/
theorem support_rank_identity (b : Basis J ℂ E)
    (C₀ : I → E →ₗ[ℂ] (W → ℂ)) (S : Finset I) :
    let A := LinearMap.toMatrix b (Pi.basisFun ℂ (I × W)) (outsideMap C₀ S)
    A.rank + finrank ℂ (SupportDimension.supported C₀ S) = finrank ℂ E := by
  classical
  dsimp only
  rw [Matrix.rank_eq_finrank_range_toLin _
      (Pi.basisFun ℂ (I × W)) b,Matrix.toLin_toMatrix,← outside_ker]
  exact (outsideMap C₀ S).finrank_range_add_finrank_ker

omit [DecidableEq I] [DecidableEq W] in
/-- Clearing a common NONZERO denominator does not change the
support dimension. This makes the polynomial rank calculation
apply to the actual rational chart on its domain of definition. -/
theorem cleared_support_rank (b : Basis J ℂ E)
    (C₀ : I → E →ₗ[ℂ] (W → ℂ)) (S : Finset I)
    (M : Matrix (I × W) J ℂ) (d : ℂ) (hd : d≠0)
    (hM : M = d • LinearMap.toMatrix b (Pi.basisFun ℂ (I × W))
      (outsideMap C₀ S)) :
    M.rank + finrank ℂ (SupportDimension.supported C₀ S) = finrank ℂ E := by
  classical
  rw [hM,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd)]
  exact support_rank_identity b C₀ S

omit [FiniteDimensional ℂ E] [DecidableEq I] [DecidableEq W] [DecidableEq J] in
/-- Simultaneous generic support minima on a genuine common open.
The polynomial matrices may also be evaluated at singular tuples;
the chosen maximum is attained in the nonzero open by the product
argument. Hence only valid tuples are used in the support identity. -/
theorem simultaneous_support_minima
    (C₀ : (P → ℂ) → I → E →ₗ[ℂ] (W → ℂ))
    (M : Finset I → Matrix (I × W) J (MvPolynomial P ℂ))
    (Q : MvPolynomial P ℂ) (hQ : Q≠0)
    (hidentity : ∀ (x : P → ℂ), eval x Q≠0 → ∀ S : Finset I,
      ((M S).map (eval x)).rank +
        finrank ℂ (SupportDimension.supported (C₀ x) S) = finrank ℂ E) :
    ∃ x : P → ℂ, eval x Q≠0 ∧
      ∀ (y : P → ℂ), eval y Q≠0 → ∀ S : Finset I,
        finrank ℂ (SupportDimension.supported (C₀ x) S) ≤
          finrank ℂ (SupportDimension.supported (C₀ y) S) := by
  classical
  obtain ⟨x,hx,hmax⟩ := GenericRankOpen.simultaneous_maximal_ranks M Q hQ
  refine ⟨x,hx,?_⟩
  intro y hy S
  have H₁ := hidentity x hx S
  have H₂ := hidentity y hy S
  have H₃ := hmax S y
  omega

end Rank

/-- Equal-cardinality support intersections have equal dimensions
at the common minimum, provided valid actual tuples can be
transported in both directions. These transports are the label
permutations of the original proof. -/
theorem equal_support_at_common_minimum
    (C₀ : (P → ℂ) → I → E →ₗ[ℂ] (W → ℂ))
    (Q : MvPolynomial P ℂ) (x : P → ℂ) (hx : eval x Q≠0)
    (hmin : ∀ (y : P → ℂ), eval y Q≠0 → ∀ S : Finset I,
        finrank ℂ (SupportDimension.supported (C₀ x) S) ≤
          finrank ℂ (SupportDimension.supported (C₀ y) S))
    (S T : Finset I)
    (hST : ∀ y : P → ℂ, eval y Q≠0 → ∃ z : P → ℂ, eval z Q≠0 ∧
      finrank ℂ (SupportDimension.supported (C₀ y) S) =
        finrank ℂ (SupportDimension.supported (C₀ z) T))
    (hTS : ∀ y : P → ℂ, eval y Q≠0 → ∃ z : P → ℂ, eval z Q≠0 ∧
      finrank ℂ (SupportDimension.supported (C₀ y) T) =
        finrank ℂ (SupportDimension.supported (C₀ z) S)) :
    finrank ℂ (SupportDimension.supported (C₀ x) S) =
      finrank ℂ (SupportDimension.supported (C₀ x) T) := by
  obtain ⟨y,hy,hY⟩ := hST x hx
  obtain ⟨z,hz,hZ⟩ := hTS x hx
  apply le_antisymm
  · rw [hZ]
    exact hmin z hz S
  · rw [hY]
    exact hmin y hy T

#print axioms outside_ker
#print axioms support_rank_identity
#print axioms cleared_support_rank
#print axioms simultaneous_support_minima
#print axioms equal_support_at_common_minimum
end ResearchVerification.Friedland.RectH2.SupportRankBridge
