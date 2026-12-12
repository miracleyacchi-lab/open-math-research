import ResearchVerification.Friedland.RectH2.PolynomialEvaluationRegularity

/-! Canonical §2.1: the common annihilator of actual quadratic evaluations.
All finite exceptions refer to the same polynomial-column matrix.
This is a draft, not a checked implementation of the generic rank theorem. -/
namespace ResearchVerification.Friedland.RectH2.PolynomialEvaluationAnnihilator

open Matrix Polynomial
open PolynomialEvaluationRegularity
open scoped BigOperators

variable {I J : Type} [Fintype I] [Fintype J]

/-- A linear functional on the finite coordinate space is the row
of its values on the coordinate basis. No Hermitian conjugation. -/
theorem dual_coordinates (φ : Module.Dual ℂ (I → ℂ)) (v : I → ℂ) :
    φ v = ∑ i : I, φ (Pi.single i 1) * v i := by
  classical
  have hv : (∑ i : I, v i • Pi.single i (1 : ℂ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    φ v = φ (∑ i : I, v i • Pi.single i (1 : ℂ)) := congrArg φ hv.symm
    _ = ∑ i : I, φ (Pi.single i 1) * v i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      exact mul_comm _ _

/-- Double annihilator at a single node, in the exact bilinear pairing
used in the paper. This supplies the pointwise image hypothesis of
`polynomial_membership` from all actual evaluation rows. -/
theorem pointwise_membership_of_tests (M : Matrix I J ℂ) (f : I → ℂ)
    (h : ∀ r : I → ℂ, (∀ j : J, ∑ i : I, r i * M i j = 0) →
      ∑ i : I, r i * f i = 0) : ∃ c : J → ℂ, M.mulVec c = f := by
  classical
  let W := LinearMap.range M.mulVecLin
  have hf : f ∈ W := by
    apply (Submodule.forall_mem_dualAnnihilator_apply_eq_zero_iff W f).mp
    intro φ hφ
    rw [dual_coordinates]
    apply h
    intro j
    rw [← dual_coordinates]
    have hcol : (fun i => M i j) ∈ W := by
      refine ⟨Pi.single j 1, ?_⟩
      funext i
      simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Pi.single_apply]
    exact (Submodule.mem_dualAnnihilator W φ).mp hφ _ hcol
  exact hf

/-- Polynomial coefficient matrix for H₀(s)=A₀+sA₁+s²A₂. -/
noncomputable def quadratic (A₀ A₁ A₂ : Matrix I J ℂ) : Matrix I J P :=
  fun i j => C (A₀ i j) + C (A₁ i j) * X + C (A₂ i j) * X^2

/-- The coefficient at n+2, computed before using any degree bound. -/
theorem quadratic_coeff (A₀ A₁ A₂ : Matrix I J ℂ) (v : J → P) (n : ℕ) (i : I) :
    ((quadratic A₀ A₁ A₂).mulVec v i).coeff (n+2) =
      ∑ j : J, (A₀ i j * (v j).coeff (n+2) +
        A₁ i j * (v j).coeff (n+1) + A₂ i j * (v j).coeff n) := by
  classical
  simp only [Matrix.mulVec, dotProduct, quadratic, finsetSum_coeff, add_mul,
    coeff_add, mul_assoc, coeff_C_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_X_mul, coeff_X_pow_mul]

/-- Full leading rank forces the coefficient vector to be constant
if the product has degree at most two. Descending the common degree
bound avoids selecting a maximal component. -/
theorem constant_of_degree_bound (A₀ A₁ A₂ : Matrix I J ℂ)
    (h₂ : Function.Injective A₂.mulVec) (v : J → P)
    (hF : ∀ i, ((quadratic A₀ A₁ A₂).mulVec v i).natDegree ≤ 2) :
    ∃ c : J → ℂ, v = fun j => C (c j) := by
  classical
  have step : ∀ n : ℕ, (∀ j, (v j).natDegree ≤ n) →
      ∃ c : J → ℂ, v = fun j => C (c j) := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact ⟨fun j => (v j).coeff 0, funext fun j => eq_C_of_natDegree_le_zero (hn j)⟩
    | succ n ih =>
      intro hn
      have htop : A₂.mulVec (fun j => (v j).coeff (n+1)) = 0 := by
        funext i
        have h := quadratic_coeff A₀ A₁ A₂ v (n+1) i
        have hzero : ((quadratic A₀ A₁ A₂).mulVec v i).coeff (n+1+2) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by have := hF i; omega)
        rw [hzero] at h
        have hz₁ : ∀ j, (v j).coeff (n+1+1) = 0 := fun j =>
          coeff_eq_zero_of_natDegree_lt (by have := hn j; omega)
        have hz₂ : ∀ j, (v j).coeff (n+1+2) = 0 := fun j =>
          coeff_eq_zero_of_natDegree_lt (by have := hn j; omega)
        simp only [hz₁, hz₂, mul_zero, zero_add] at h
        exact h.symm
      have hc : (fun j => (v j).coeff (n+1)) = 0 :=
        h₂ (htop.trans (Matrix.mulVec_zero _).symm)
      apply ih
      intro j
      by_contra hnot
      have hdeg : (v j).natDegree = n+1 := by have := hn j; omega
      have hzero := congrFun hc j
      have hv : v j ≠ 0 := by
        intro hv
        rw [hv, natDegree_zero] at hdeg
        omega
      change (v j).coeff (n+1) = 0 at hzero
      rw [← hdeg, coeff_natDegree] at hzero
      exact hv (leadingCoeff_eq_zero.mp hzero)
  apply step (∑ j : J, (v j).natDegree)
  intro j
  exact Finset.single_le_sum (fun k _ => Nat.zero_le ((v k).natDegree)) (Finset.mem_univ j)

/-- The common annihilator is precisely the original polynomial-column
space, even after deleting a finite set of evaluation nodes. The
nonzero fixed minor and full leading rank are the original paper's
chart hypotheses, not conclusions about generic coefficient spaces. -/
theorem common_annihilator (A₀ A₁ A₂ : Matrix I J ℂ) (F : I → P)
    (pick : J → I) [DecidableEq J]
    (hminor : (selected (quadratic A₀ A₁ A₂) pick).det ≠ 0)
    (hH : ∀ s : ℂ, Function.Injective
      (((quadratic A₀ A₁ A₂).map (fun z => z.eval s)).mulVec))
    (h₂ : Function.Injective A₂.mulVec) (hF : ∀ i, (F i).natDegree ≤ 2)
    (E : Set ℂ) (hE : E.Finite) :
    (∀ s ∉ E, ∀ r : I → ℂ,
      (∀ j : J, ∑ i : I, r i * ((quadratic A₀ A₁ A₂) i j).eval s = 0) →
        ∑ i : I, r i * (F i).eval s = 0) ↔
      ∃ c : J → ℂ, (quadratic A₀ A₁ A₂).mulVec (fun j => C (c j)) = F := by
  constructor
  · intro ht
    have hp : ∀ s ∉ E, ∃ c : J → ℂ,
      (((quadratic A₀ A₁ A₂).map (fun z => z.eval s)).mulVec c) =
        fun i => (F i).eval s := by
      intro s hs
      exact pointwise_membership_of_tests _ _ (ht s hs)
    obtain ⟨v, hv⟩ := polynomial_membership (quadratic A₀ A₁ A₂) F pick hminor hH E hE hp
    have hd : ∀ i, ((quadratic A₀ A₁ A₂).mulVec v i).natDegree ≤ 2 := by
      intro i
      rw [hv]
      exact hF i
    obtain ⟨c, hc⟩ := constant_of_degree_bound A₀ A₁ A₂ h₂ v hd
    exact ⟨c, by rw [hc] at hv; exact hv⟩
  · rintro ⟨c, hc⟩ s _ r hr
    have hval : ∀ i, (F i).eval s = ∑ j : J,
        ((quadratic A₀ A₁ A₂) i j).eval s * c j := by
      intro i
      rw [← hc, eval_mulVec]
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hval, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hr, zero_mul]
    simp

#print axioms dual_coordinates
#print axioms pointwise_membership_of_tests
#print axioms quadratic_coeff
#print axioms constant_of_degree_bound
#print axioms common_annihilator
end ResearchVerification.Friedland.RectH2.PolynomialEvaluationAnnihilator
