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

section RepairedSupport

/-- The support of the repaired kernel is the intersection in the
fixed old residual space. This equivalence allows the kernel itself
to vary with the actual right tuple without choosing varying bases. -/
noncomputable def restrictedSupportEquiv
    (K : Submodule ℂ E) (C₀ : I → E →ₗ[ℂ] (W → ℂ)) (S : Finset I) :
    SupportDimension.supported (fun i => (C₀ i).comp K.subtype) S ≃ₗ[ℂ]
      ↥(K ⊓ SupportDimension.supported C₀ S) where
  toFun v := ⟨v.val.val,⟨v.val.property,v.property⟩⟩
  invFun v := ⟨⟨v.val,v.property.1⟩,v.property.2⟩
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv v := by
    apply Subtype.ext
    rfl
  map_add' v w := by
    apply Subtype.ext
    rfl
  map_smul' c v := by
    apply Subtype.ext
    rfl

/-- Stack the actual repair with the masked original column maps,
allowing different nonzero clearing factors on the two row sets. -/
noncomputable def combinedMap {F : Type}
    (A : E →ₗ[ℂ] (F → ℂ))
    (C₀ : I → E →ₗ[ℂ] (W → ℂ)) (S : Finset I)
    (d₁ d₂ : ℂ) : E →ₗ[ℂ] (F ⊕ (I × W) → ℂ) where
  toFun v := Sum.elim (fun i => d₁*A v i) (fun j => d₂*outsideMap C₀ S v j)
  map_add' v w := by
    funext q
    cases q <;> simp [map_add,Pi.add_apply,mul_add]
  map_smul' c v := by
    funext q
    cases q <;> simp [map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem combined_ker {F : Type}
    (A : E →ₗ[ℂ] (F → ℂ))
    (C₀ : I → E →ₗ[ℂ] (W → ℂ)) (S : Finset I)
    (d₁ d₂ : ℂ) (h₁ : d₁≠0) (h₂ : d₂≠0) :
    LinearMap.ker (combinedMap A C₀ S d₁ d₂)=
      LinearMap.ker A ⊓ SupportDimension.supported C₀ S := by
  ext v
  change combinedMap A C₀ S d₁ d₂ v=0 ↔
    v ∈ LinearMap.ker A ∧ v ∈ SupportDimension.supported C₀ S
  rw [← outside_ker C₀ S,LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    constructor
    · funext i
      have he : d₁*A v i=0 := congrFun h (.inl i)
      exact (mul_eq_zero.mp he).resolve_left h₁
    · funext j
      have he : d₂*outsideMap C₀ S v j=0 := congrFun h (.inr j)
      exact (mul_eq_zero.mp he).resolve_left h₂
  · rintro ⟨ha,hc⟩
    funext q
    cases q <;> simp [combinedMap,ha,hc]

/-- Rank-nullity for the stacked polynomial matrix on the FIXED
old kernel basis. In contrast to the old support-rank lemma, this
identity counts the support intersection of the repaired kernel. -/
theorem cleared_combined_rank {F : Type}
    [Fintype F] [Fintype I] [Fintype W] [Fintype J] [DecidableEq J]
    [FiniteDimensional ℂ E]
    (b : Basis J ℂ E) (A : E →ₗ[ℂ] (F → ℂ))
    (C₀ : I → E →ₗ[ℂ] (W → ℂ)) (S : Finset I)
    (U : Matrix F J ℂ) (V : Matrix (I × W) J ℂ)
    (d₁ d₂ : ℂ) (h₁ : d₁≠0) (h₂ : d₂≠0)
    (hU : U=d₁ • LinearMap.toMatrix b (Pi.basisFun ℂ F) A)
    (hV : V=d₂ • LinearMap.toMatrix b (Pi.basisFun ℂ (I × W))
      (outsideMap C₀ S)) :
    (FiniteDeformation.stack U V).rank +
      finrank ℂ ↥(LinearMap.ker A ⊓ SupportDimension.supported C₀ S)=
        finrank ℂ E := by
  classical
  let T := combinedMap A C₀ S d₁ d₂
  have hM : FiniteDeformation.stack U V =
      LinearMap.toMatrix b (Pi.basisFun ℂ (F ⊕ (I × W))) T := by
    ext q j
    cases q with
    | inl i =>
      change U i j=_
      rw [hU,Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply]
      simp [Pi.basisFun_repr,T,combinedMap]
    | inr i =>
      change V i j=_
      rw [hV,Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply]
      simp [Pi.basisFun_repr,T,combinedMap]
  rw [hM,Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ _) b,
    Matrix.toLin_toMatrix,← combined_ker A C₀ S d₁ d₂ h₁ h₂]
  exact T.finrank_range_add_finrank_ker

end RepairedSupport

#print axioms restrictedSupportEquiv
#print axioms combined_ker
#print axioms cleared_combined_rank
#print axioms outside_ker
#print axioms support_rank_identity
#print axioms cleared_support_rank
#print axioms simultaneous_support_minima
#print axioms equal_support_at_common_minimum
end ResearchVerification.Friedland.RectH2.SupportRankBridge
