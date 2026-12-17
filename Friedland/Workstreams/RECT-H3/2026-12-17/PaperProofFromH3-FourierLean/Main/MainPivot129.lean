import MainConic129
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Literal column sums and physical/virtual coefficient recovery for the main conics. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
noncomputable section

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

/-- The actual normalized radial-independent weights; at an owner
    its factor is zero, so this direction contributes nothing. -/
def baseWeight (lam : ℂ) (v β : I → ℂ) (i : I) : ℂ :=
  (v i - lam) * β i

def extraWeight (lam η : ℂ) (w γ : K → ℂ) (k : K) : ℂ :=
  scale lam η * (w k - η) * γ k

def extraFirst (φ : K → I → ℂ) (z : K → ℂ) (i : I) : ℂ :=
  ∑ k, z k * φ k i

def extraLast (φ : K → I → ℂ) (w z : K → ℂ) (i : I) : ℂ :=
  ∑ k, w k * (z k * φ k i)

/-- One column of the genuine projected relation: the selected base/extra
    physical first marks and their actual codes, plus the actual projected
    infinity radial with code rad. An owner has zero image under columnMap,
    rather than the virtual test direction. -/
def physicalColumn (lam η u : ℂ) (v β : I → ℂ) (w γ : K → ℂ)
    (φ : K → I → ℂ) (rad : I → ℂ) (i : I) : ℂ × ℂ :=
  ((∑ k, β k * (columnMap lam η u (conicB (v k))).1 *
      (if k = i then 1 else 0)) +
    (∑ k, γ k * (columnMap lam η u (conicA (w k))).1 * φ k i) +
    (columnMap lam η u conicInfinity).1 * rad i,
  (∑ k, β k * (columnMap lam η u (conicB (v k))).2 *
      (if k = i then 1 else 0)) +
    (∑ k, γ k * (columnMap lam η u (conicA (w k))).2 * φ k i) +
    (columnMap lam η u conicInfinity).2 * rad i)

theorem physicalColumn_formula (lam η u : ℂ) (v β : I → ℂ) (w γ : K → ℂ)
    (φ : K → I → ℂ) (rad : I → ℂ) (i : I) (hη : η ≠ 1) :
    physicalColumn lam η u v β w γ φ rad i =
      ((1 - u * v i) * baseWeight lam v β i +
          extraFirst φ (extraWeight lam η w γ) i,
       baseWeight lam v β i + extraLast φ w (extraWeight lam η w γ) i +
          scale lam η * rad i) := by
  have hextra₁ :
      ∑ k : K, γ k * (columnMap lam η u (conicA (w k))).1 * φ k i =
        extraFirst φ (extraWeight lam η w γ) i := by
    unfold extraFirst
    apply Finset.sum_congr rfl
    intro k _
    rw [map_conicA _ _ _ _ hη]
    simp only [extraWeight]
    ring
  have hextra₂ :
      ∑ k : K, γ k * (columnMap lam η u (conicA (w k))).2 * φ k i =
        extraLast φ w (extraWeight lam η w γ) i := by
    unfold extraLast
    apply Finset.sum_congr rfl
    intro k _
    rw [map_conicA _ _ _ _ hη]
    simp only [extraWeight]
    ring
  have hbase₁ :
      ∑ k : I, β k * (columnMap lam η u (conicB (v k))).1 *
        (if k = i then 1 else 0) =
      (1 - u * v i) * baseWeight lam v β i := by
    simp only [map_conicB, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, baseWeight]
    ring
  have hbase₂ :
      ∑ k : I, β k * (columnMap lam η u (conicB (v k))).2 *
        (if k = i then 1 else 0) = baseWeight lam v β i := by
    simp only [map_conicB, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, baseWeight]
    ring
  unfold physicalColumn
  rw [hextra₁, hextra₂, hbase₁, hbase₂, map_infinity]
  simp

private theorem pivot_iff (p b x y r : ℂ) (hp : p ≠ 0) :
    (p * b + x = 0 ∧ b + y + r = 0) ↔
      (b = -x / p ∧ r = x / p - y) := by
  have hh : p * (x / p) = x := by
    rw [mul_comm, div_mul_cancel₀ _ hp]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hb : b = -x / p := by
      apply (eq_div_iff hp).2
      linear_combination h₁
    exact ⟨hb, by rw [hb, neg_div] at h₂; linear_combination h₂⟩
  · rintro ⟨rfl, rfl⟩
    rw [neg_div]
    exact ⟨by linear_combination -hh, by ring⟩

/-- Eliminate the basis-code base pivot without weakening the physical
    zero-relation equations. The second condition is the last-coordinate
    residual passed to the cyclic recurrence. -/
theorem physicalColumn_zero_iff (lam η u : ℂ) (v β : I → ℂ) (w γ : K → ℂ)
    (φ : K → I → ℂ) (rad : I → ℂ) (i : I) (hη : η ≠ 1)
    (hp : 1 - u * v i ≠ 0) :
    physicalColumn lam η u v β w γ φ rad i = (0, 0) ↔
      (baseWeight lam v β i =
          -extraFirst φ (extraWeight lam η w γ) i / (1 - u * v i) ∧
      scale lam η * rad i =
          extraFirst φ (extraWeight lam η w γ) i / (1 - u * v i) -
            extraLast φ w (extraWeight lam η w γ) i) := by
  rw [physicalColumn_formula _ _ _ _ _ _ _ _ _ _ hη, Prod.ext_iff]
  exact pivot_iff _ _ _ _ _ hp

omit [Fintype I] [Fintype K] [DecidableEq I] in
/-- When an actual direction was omitted because it is its own radial,
    its coefficient is zero by the physical ownership mask. At all other
    positions the normalized multipliers are nonzero. -/
theorem recover_physical_coefficients (lam η : ℂ) (v β : I → ℂ) (w γ : K → ℂ)
    (hlam : lam ≠ 0) (hη : η ≠ 1)
    (hβowner : ∀ i, v i = lam → β i = 0)
    (hγowner : ∀ k, w k = η → γ k = 0)
    (hβ : ∀ i, baseWeight lam v β i = 0)
    (hγ : ∀ k, extraWeight lam η w γ k = 0) :
    β = 0 ∧ γ = 0 := by
  constructor
  · funext i
    change β i = 0
    rcases mul_eq_zero.mp (hβ i) with h | h
    · exact hβowner i (sub_eq_zero.mp h)
    · exact h
  · funext k
    change γ k = 0
    rcases mul_eq_zero.mp (hγ k) with h | h
    · exact hγowner k (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
        (scale_ne_zero hlam hη)))
    · exact h

#print axioms physicalColumn_formula
#print axioms physicalColumn_zero_iff
#print axioms recover_physical_coefficients
end
end RectangularH3.FortyEight.Fourier.Main
