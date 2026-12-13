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

section SecondaryShapes
open scoped BigOperators

/-- The HIGH case of the original paper. Left paths are short,
middle and long, while right paths are long and short. -/
abbrev HighLeft (h k e : ℕ) := Fin (h+k) ⊕ (Fin e ⊕ Fin h)
abbrev HighRight (n w : ℕ) := Fin n ⊕ Fin w

def highLeftLength (t h k e : ℕ) : HighLeft h k e → ℕ :=
  Sum.elim (fun _ => t) (Sum.elim (fun _ => t+1) (fun _ => t+2))

def highRightLength (t n w : ℕ) : HighRight n w → ℕ :=
  Sum.elim (fun _ => t+1) (fun _ => t)

/-- The LOW case: keep the left balanced and unbalance the right. -/
abbrev LowLeft (n w : ℕ) := Fin n ⊕ Fin w
abbrev LowRight (h k e : ℕ) := Fin (h+k) ⊕ (Fin e ⊕ Fin h)

def lowLeftLength (t n w : ℕ) : LowLeft n w → ℕ :=
  Sum.elim (fun _ => t) (fun _ => t+1)

def lowRightLength (t h k e : ℕ) : LowRight h k e → ℕ :=
  Sum.elim (fun _ => t+1) (Sum.elim (fun _ => t) (fun _ => t-1))

/-- HIGH secondary kernel and transpose-kernel counts. The only
nonzero kernel blocks are right-long/left-short, with gap one.
The transpose gives exactly the original cokernel counts. -/
theorem high_secondary_dimensions (t h k e n w : ℕ) :
    finrank ℂ (LinearMap.ker (pairedLin (highLeftLength t h k e)
      (highRightLength t n w)))=h*n+2*h*w+e*w ∧
    finrank ℂ (LinearMap.ker (pairedLin (highRightLength t n w)
      (highLeftLength t h k e)))=(h+k)*n := by
  constructor
  · rw [grouped_kernel_dimension]
    simp [highLeftLength,highRightLength,Fintype.sum_sum_type,
      Finset.sum_const,Nat.mul_comm,Nat.mul_add]; ring
  · rw [grouped_kernel_dimension]
    simp [highLeftLength,highRightLength,Fintype.sum_sum_type,
      Finset.sum_const,Nat.mul_comm,Nat.mul_add,Nat.add_mul]

/-- LOW secondary counts, with the same orientation convention. -/
theorem low_secondary_dimensions (t h k e n w : ℕ) (ht : 1≤t) :
    finrank ℂ (LinearMap.ker (pairedLin (lowLeftLength t n w)
      (lowRightLength t h k e)))=h*n+2*h*w+e*w ∧
    finrank ℂ (LinearMap.ker (pairedLin (lowRightLength t h k e)
      (lowLeftLength t n w)))=(h+k)*n := by
  have h1 : t-(t-1)=1 := by omega
  have h2 : t+1-(t-1)=2 := by omega
  have hz : t-1-(t+1)=0 := by omega
  constructor
  · rw [grouped_kernel_dimension]
    simp [lowLeftLength,lowRightLength,Fintype.sum_sum_type,
      h1,h2,Finset.sum_const,Nat.mul_comm,Nat.mul_add,Nat.add_mul] <;> ring
  · rw [grouped_kernel_dimension]
    simp [lowLeftLength,lowRightLength,Fintype.sum_sum_type,
      hz,Finset.sum_const,Nat.mul_comm,Nat.mul_add]

/-- The actual source of the paper's HIGH secondary map has precisely
one coordinate on every selected short/long pair; every other
pair has zero kernel. This is an exact finite-dimensional statement. -/
theorem high_kernel_support (t h k e n w : ℕ)
    (g : HighLeft h k e) (j : HighRight n w) :
    highRightLength t n w j-highLeftLength t h k e g =
      match g,j with
      | .inl _,.inl _ => 1
      | _,_ => 0 := by
  rcases g with g|g|g <;> rcases j with j|j <;>
    simp [highRightLength,highLeftLength]

theorem low_kernel_support (t h k e n w : ℕ)
    (g : LowLeft n w) (j : LowRight h k e) :
    lowRightLength t h k e j-lowLeftLength t n w g =
      match g,j with
      | .inl _,.inl _ => 1
      | _,_ => 0 := by
  rcases g with g|g <;> rcases j with j|j|j <;>
    (simp [lowLeftLength,lowRightLength]; omega)

end SecondaryShapes

#print axioms high_secondary_dimensions
#print axioms low_secondary_dimensions
#print axioms high_kernel_support
#print axioms low_kernel_support
#print axioms blockKernelEquiv
#print axioms grouped_kernel_dimension
#print axioms injective_of_ordered_lengths
#print axioms grouped_kernel_dimension_of_reverse
end ResearchVerification.Friedland.RectH2.GroupedPathKernel
