import ResearchVerification.Friedland.RectH2.ActualPathBlocks

/-! RECT-H2, pinned 206ad431 §3.1: sum of the actual canonical
path-pair kernel dimensions. The entire residual kernel is a
linear product of the checked finite anti-diagonal kernels. -/
namespace ResearchVerification.Friedland.RectH2.GroupedPathKernel

open Matrix Module WeightedMoments ActualPathBlocks
open scoped BigOperators
variable {G H : Type} [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H]

noncomputable def pairedLin (s : G → ℕ) (t : H → ℕ) :
    Matrix (Input s) (Output t) ℂ →ₗ[ℂ] Matrix (Output s) (Input t) ℂ where
  toFun := paired s t
  map_add' X Y := by
    simp only [paired,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' c X := by
    simp only [paired,Matrix.mul_smul,Matrix.smul_mul,smul_add,RingHom.id_apply]

/-- Every actual kernel element splits into its genuine pair blocks,
and every family of block kernel elements reassembles uniquely.
This is a linear equivalence, not just an upper bound on dimension. -/
noncomputable def blockKernelEquiv (s : G → ℕ) (t : H → ℕ) :
    LinearMap.ker (pairedLin s t) ≃ₗ[ℂ]
      (∀ g : G, ∀ h : H,
        LinearMap.ker (CanonicalMatrix.pair (t h) (s g)).mulVecLin) where
  toFun X g h :=
    ⟨block s t X.val g h,
      LinearMap.mem_ker.mpr
        ((paired_zero_iff s t X.val).mp (LinearMap.mem_ker.mp X.property) g h)⟩
  invFun Z := ⟨fun i j => (Z i.1 j.1).val (j.2,i.2), by
    apply LinearMap.mem_ker.mpr
    change paired s t (fun i j => (Z i.1 j.1).val (j.2,i.2))=0
    apply (paired_zero_iff s t _).mpr
    intro g h
    exact LinearMap.mem_ker.mp (Z g h).property⟩
  left_inv X := by
    apply Subtype.ext
    funext i j
    cases i
    cases j
    rfl
  right_inv Z := by
    funext g h
    apply Subtype.ext
    rfl
  map_add' X Y := by
    funext g h
    apply Subtype.ext
    rfl
  map_smul' c X := by
    funext g h
    apply Subtype.ext
    rfl

/-- The exact residual dimension kappa from the original proof. -/
theorem grouped_kernel_dimension (s : G → ℕ) (t : H → ℕ) :
    finrank ℂ (LinearMap.ker (pairedLin s t)) =
      ∑ g : G, ∑ h : H, (s g-t h) := by
  rw [(blockKernelEquiv s t).finrank_eq]
  simp only [Module.finrank_pi_fintype,PathDimensions.kernel_dimension]

/-- In the unequal-floor case all left paths are at most as long as
all right paths, so the actual projected map has trivial kernel. -/
theorem injective_of_ordered_lengths (s : G → ℕ) (t : H → ℕ)
    (h : ∀ (g : G) (j : H), s g ≤ t j) : Function.Injective (pairedLin s t) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  rw [grouped_kernel_dimension]
  simp [Nat.sub_eq_zero_of_le,h]

/-- In the opposite ordered case the dimension is the exact sum of
the nonnegative differences, including zero-length paths. -/
theorem grouped_kernel_dimension_of_reverse (s : G → ℕ) (t : H → ℕ)
    (h : ∀ (g : G) (j : H), t j ≤ s g) :
    finrank ℂ (LinearMap.ker (pairedLin s t)) +
        Fintype.card G * (∑ j : H,t j) =
      Fintype.card H * (∑ g : G,s g) := by
  rw [grouped_kernel_dimension]
  calc
    (∑ g : G, ∑ j : H, (s g-t j)) + Fintype.card G * (∑ j : H,t j) =
        ∑ g : G, ((∑ j : H, (s g-t j)) + (∑ j : H,t j)) := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_const]
    _ = ∑ g : G, ∑ j : H, s g := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (h g j))
    _ = Fintype.card H * (∑ g : G,s g) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp [Finset.sum_const]

#print axioms blockKernelEquiv
#print axioms grouped_kernel_dimension
#print axioms injective_of_ordered_lengths
#print axioms grouped_kernel_dimension_of_reverse
end ResearchVerification.Friedland.RectH2.GroupedPathKernel
