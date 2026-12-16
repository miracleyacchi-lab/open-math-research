import FortyEightIncidence
import FortyEightRowMinor
import ContactOpen


/-! TORUS §1.1, primal moving-quotient argument.
    Q is the selected radial subspace; S is the common moving preimage.
    One linear motion is required per outside velocity, not one per row or
    one per relation. No global differentiability of a relation is needed. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {b N ρ p : ℕ}

def motionCost (S : Submodule K (Fin b → V))
    (T : Fin p → Submodule K (Fin b → V)) : ℕ :=
  ∑ l, finrank K ((T l).map S.mkQ)

/-- The first variation in the quotient for the j-th second-coordinate
    velocity of outside mark i. T l is the pair tangent at the fixed
    selected mark carrying X l. -/
def OutsideMotion (Q S : Submodule K (Fin b → V))
    (T : Fin p → Submodule K (Fin b → V))
    (X : Fin p → Fin b → V) (R : Fin N → Fin b → V) (x : Fin N → V) : Prop :=
  ∀ (i : Fin N) (j : Fin b), ∃ D : (Fin b → V) →ₗ[K] ((Fin b → V) ⧸ S),
    Q ≤ LinearMap.ker D ∧
    (∀ u, D (R u) = if u = i then S.mkQ (Pi.single j (x i)) else 0) ∧
    ∀ l, D (X l) ∈ (T l).map S.mkQ

/-- Outside incidence factors through a product of the selected quotient
    tangents, not through a product of the unprojected tangent spaces. -/
theorem moving_incidence_bound (Q S : Submodule K (Fin b → V))
    (T : Fin p → Submodule K (Fin b → V))
    (X : Fin p → Fin b → V) (R : Fin N → Fin b → V) (x : Fin N → V)
    (A : Matrix (Fin p) (Fin ρ) K) (C : Matrix (Fin N) (Fin ρ) K)
    (rel : ∀ e, (∑ i, C i e • R i) - (∑ l, A l e • X l) ∈ Q)
    (motion : OutsideMotion Q S T X R x) :
    finrank K (incidence S x C) ≤ motionCost S T := by
  let U := fun l => (T l).map S.mkQ
  let L : (∀ l, U l) →ₗ[K] (Fin ρ → ((Fin b → V) ⧸ S)) :=
    LinearMap.pi fun e => ∑ l, A l e • ((U l).subtype.comp (LinearMap.proj l))
  have h : incidence S x C ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,i⟩,rfl⟩
    obtain ⟨D,hQ,hR,hX⟩ := motion i j
    refine ⟨fun l => ⟨D (X l), hX l⟩, ?_⟩
    funext e
    have eq := LinearMap.mem_ker.mp (hQ (rel e))
    rw [map_sub, map_sum, map_sum, sub_eq_zero] at eq
    simp only [map_smul,hR,smul_ite,smul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] at eq
    simp only [L,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.proj_apply,Submodule.subtype_apply]
    exact eq.symm
  apply le_trans (Submodule.finrank_mono h)
  apply le_trans (LinearMap.finrank_range_le L)
  rw [Module.finrank_pi_fintype]
  exact le_rfl

#print axioms moving_incidence_bound
end
end RectangularH3.FortyEight

/-! Extracting outside rank from scalar relations of actual lifts.
    Ignore selected radial terms only by quotienting by their span Q.
    The coefficients of the selected lifts must have independent columns;
    for the usual retained-basis relations, a pivot submatrix is 1. -/
namespace RectangularH3.FortyEight
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {p N ρ : ℕ}

theorem relation_rank (Q : Submodule K V) (X : Fin p → V) (R : Fin N → V)
    (A : Matrix (Fin p) (Fin ρ) K) (C : Matrix (Fin N) (Fin ρ) K)
    (rel : ∀ e, (∑ i, C i e • R i) - (∑ l, A l e • X l) ∈ Q)
    (hX : LinearIndependent K (fun l => Q.mkQ (X l)))
    (hA : LinearIndependent K A.col) :
    LinearIndependent K C.col := by
  let L : (Fin N → K) →ₗ[K] (V ⧸ Q) := Fintype.linearCombination K (fun i => Q.mkQ (R i))
  let M : (Fin p → K) →ₗ[K] (V ⧸ Q) := Fintype.linearCombination K (fun i => Q.mkQ (X i))
  have he : (L ∘ C.col) = (M ∘ A.col) := by
    funext e
    have h : Q.mkQ ((∑ i, C i e • R i) - ∑ l, A l e • X l) = 0 :=
      (Submodule.Quotient.mk_eq_zero Q).mpr (rel e)
    rw [map_sub, sub_eq_zero, map_sum, map_sum] at h
    simp only [map_smul] at h
    simpa only [L,M,Function.comp_apply,Fintype.linearCombination_apply, Matrix.col_apply] using h
  apply LinearIndependent.of_comp L
  rw [he]
  exact hA.map' M (LinearMap.ker_eq_bot.mpr (hX.fintypeLinearCombination_injective))

theorem relation_minor [Module ℂ V] (Q : Submodule ℂ V) (X : Fin p → V) (R : Fin N → V)
    (A : Matrix (Fin p) (Fin ρ) ℂ) (C : Matrix (Fin N) (Fin ρ) ℂ)
    (rel : ∀ e, (∑ i, C i e • R i) - (∑ l, A l e • X l) ∈ Q)
    (hX : LinearIndependent ℂ (fun l => Q.mkQ (X l)))
    (t : Fin ρ ↪ Fin p) (hA : A.submatrix t id = 1) :
    ∃ s : Fin ρ ↪ Fin N, (C.submatrix s id).det ≠ 0 := by
  have hI : LinearIndependent ℂ (A.submatrix t id).col :=
    Matrix.linearIndependent_cols_iff_isUnit.mpr (by rw [hA]; exact isUnit_one)
  let π : (Fin p → ℂ) →ₗ[ℂ] (Fin ρ → ℂ) := LinearMap.pi fun j => LinearMap.proj (t j)
  exact nonzero_row_minor C (relation_rank Q X R A C rel hX (LinearIndependent.of_comp π hI))

#print axioms relation_rank
#print axioms relation_minor
end RectangularH3.FortyEight
