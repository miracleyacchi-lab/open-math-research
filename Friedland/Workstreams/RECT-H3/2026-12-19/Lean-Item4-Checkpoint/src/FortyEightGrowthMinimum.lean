import FortyEightGrowthStep
import FortyEightMixedExit
import Mathlib.Data.Finset.Max

/-! A single minimizing subcode suffices for every multiplier and every
number of steps. Zero is a permitted competitor. -/
open Module
namespace RectangularH3.FortyEight
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {b : ℕ} (D : Fin b → Submodule K A)

noncomputable def colRank (W : Submodule K A) : ℝ :=
  ∑ j, (finrank K (D j * W) : ℝ)

def MinimalCode (d : ℝ) (C W : Submodule K A) : Prop :=
  W ≤ C ∧ ∀ W' : Submodule K A, W' ≤ C →
    colRank D W - b * d * finrank K W ≤ colRank D W' - b * d * finrank K W'

variable [FiniteDimensional K A]

theorem exists_minimal (d : ℝ) (C : Submodule K A) :
    ∃ W : Submodule K A, MinimalCode D d C W := by
  classical
  let σ : Submodule K A → ℕ × ℕ := fun W => (∑ j, finrank K (D j * W), finrank K W)
  let s := σ '' Set.Iic C
  have hs : s.Finite := by
    apply (Set.finite_Iic (b * finrank K A, finrank K A)).subset
    rintro _ ⟨W, _, rfl⟩
    refine ⟨?_, W.finrank_le⟩
    change ∑ j, finrank K (D j * W) ≤ b * finrank K A
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => (D j * W).finrank_le
  have hmem : ∀ W : Submodule K A, W ≤ C → σ W ∈ hs.toFinset :=
    fun W hw => hs.mem_toFinset.mpr ⟨W, hw, rfl⟩
  let f : ℕ × ℕ → ℝ := fun y => y.1 - b * d * y.2
  obtain ⟨z, hz, hf⟩ := hs.toFinset.exists_min_image f ⟨σ C, hmem C le_rfl⟩
  obtain ⟨W, hw, rfl⟩ := hs.mem_toFinset.mp hz
  refine ⟨W, hw, fun W' hw' => ?_⟩
  simpa [f, σ, colRank] using hf (σ W') (hmem W' hw')

variable {D} {d : ℝ} {C W : Submodule K A}

omit [FiniteDimensional K A] in
theorem MinimalCode.budget (h : MinimalCode D d C W) :
    b * d * ((finrank K C : ℝ) - finrank K W) ≤ colRank D C := by
  have hnonneg : 0 ≤ colRank D W :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [h.2 C le_rfl, hnonneg]

theorem MinimalCode.adjoin (h : MinimalCode D d C W)
    (U : Submodule K A) (x : A) (hu : colRank D U ≤ b * d * finrank K U) :
    colRank D (U ⊔ Submodule.span K {x} * W) ≤
    b * d * finrank K (U ⊔ Submodule.span K {x} * W : Submodule K A) := by
  let W' := W ⊓ U.comap (LinearMap.mulLeft K x)
  let V := U ⊔ Submodule.span K {x} * W
  have hmin := h.2 W' (inf_le_left.trans h.1)
  have hcols : colRank D V + colRank D W' ≤ colRank D U + colRank D W := by
    unfold colRank
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact_mod_cast growth_step (D i) W U x
  have hdim : (finrank K V : ℝ) + finrank K W' = finrank K U + (finrank K W : ℝ) := by
    have heq : V = U ⊔ W.map (LinearMap.mulLeft K x) := by
      unfold V
      rw [singleton_left_map]
    rw [heq]
    exact_mod_cast rank_increment W U (LinearMap.mulLeft K x)
  change colRank D V ≤ b * d * finrank K V
  linarith only [hmin, hcols, hu, congrArg (fun z : ℝ => b * d * z) hdim]

/-- MIXED_GROWTH (5) without requiring any invertible diagonal element. -/
theorem MinimalCode.multiplier (h : MinimalCode D d C W) (X : Submodule K A) :
    colRank D (X * W) ≤ b * d * finrank K (X * W) := by
  classical
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian X
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.bot_mul]
    simp [colRank]
    apply Finset.sum_nonpos
    intro i _
    rw [Submodule.mul_bot]
    simp
  | @insert x s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, Submodule.sup_mul, sup_comm]
    exact h.adjoin _ x ih

#print axioms exists_minimal
#print axioms MinimalCode.budget
#print axioms MinimalCode.adjoin
#print axioms MinimalCode.multiplier
end RectangularH3.FortyEight
