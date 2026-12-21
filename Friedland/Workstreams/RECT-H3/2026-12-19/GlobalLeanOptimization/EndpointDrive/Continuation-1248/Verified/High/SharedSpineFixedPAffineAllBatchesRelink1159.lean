import SharedSpineFixedPSectionGuardRelink1159
import SharedSpineSchubertNormalAffineMatrix

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial
variable {K D B : Type} [Field K] [CharZero K] [Fintype D] [DecidableEq B]
variable {b₀ k f d : ℕ}

abbrev ActualBatchLabels (batch : Fin k → B) (g : B) :=
  {i : Fin k // batch i = g}

abbrev ActualBatchCoreRows (batch : Fin k → B) (g : B) (d : ℕ) :=
  ActualBatchLabels batch g × Fin d

noncomputable def normalAffineBatchZ
    (batch : Fin k → B) (g : B) :
    Matrix (ActualBatchCoreRows batch g d) (Fin b₀)
      (MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) :=
  fun i j => X (Sum.inr (Sum.inl (i.1.val, Sum.inl j, i.2)))

noncomputable def normalAffineBatchTheta
    (batch : Fin k → B) (g : B) :
    Matrix (ActualBatchCoreRows batch g d) D
      (MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) :=
  fun i j => X (Sum.inr (Sum.inl (i.1.val, Sum.inr j, i.2)))

omit [CharZero K] [Fintype D] in
theorem normalAffineBatch_prescribe_center (batch : Fin k → B) (g : B)
    (Z₀ : Matrix (ActualBatchCoreRows batch g d) (Fin b₀) K)
    (Θ₀ : Matrix (ActualBatchCoreRows batch g d) D K) :
    ∃ x₀ : NormalFrameAffineVars b₀ k f d D → K,
      (normalAffineBatchZ (f := f) (D := D) batch g).map (eval x₀) = Z₀ ∧
      (normalAffineBatchTheta (b₀ := b₀) (f := f) batch g).map (eval x₀) = Θ₀ := by
  classical
  let u : NormalFrameAffineVars b₀ k f d D → K :=
    Sum.elim (fun _ => 0) (Sum.elim
      (fun p => if hh : batch p.1 = g then
        p.2.1.elim (Z₀ (⟨p.1,hh⟩,p.2.2)) (Θ₀ (⟨p.1,hh⟩,p.2.2))
        else 0) (fun _ => 0))
  refine ⟨u, ?_, ?_⟩ <;> ext ⟨i,l⟩ j
  · simp [normalAffineBatchZ, u, i.property]
  · simp [normalAffineBatchTheta, u, i.property]

/-- All additional rows use the SAME actual P. These are the literal H-entry
variables of the already proved affine Schubert normal chart, not a new
independent variable family. The nonzero input is Q's pullback after freezing
the first construction and scalar data, not Q at any of the centers. -/
theorem normalAffine_sameP_Q_safe_all_batches
    {G : Type*} [Fintype G]
    (batch : Fin k → B) (g : G → B)
    (P : Matrix D (Fin b₀) K) (A₁ : Matrix (Fin b₀) (Fin b₀) K)
    (lam : ∀ j, ActualBatchLabels batch (g j) → K)
    (L : ∀ j, Matrix (ActualBatchCoreRows batch (g j) d)
      (ActualBatchCoreRows batch (g j) d) K)
    (A₀ : G → Matrix (Fin b₀) (Fin b₀) K)
    (E : ∀ j, Matrix (Fin b₀) (ActualBatchCoreRows batch (g j) d) K)
    (Z₀ : ∀ j, Matrix (ActualBatchCoreRows batch (g j) d) (Fin b₀) K)
    (Θ₀ : ∀ j, Matrix (ActualBatchCoreRows batch (g j) d) D K)
    (hPiv : ∀ j, Z₀ j * E j = 1)
    (hEq : ∀ j, Z₀ j * A₀ j + Θ₀ j * P = L j * Z₀ j)
    (hRank : ∀ j i, Function.Injective (fixedPBatchPencil P (lam j i) (A₀ j)).mulVec)
    (hDirect : ∀ j, Function.Injective (fixedPDirectnessMatrix P (lam j) (A₀ j)).mulVec)
    (hSpec : ∀ j, (A₀ j - A₁).charpoly.Separable)
    (Q : MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) (hQ : Q ≠ 0) :
    ∃ x : NormalFrameAffineVars b₀ k f d D → K, eval x Q ≠ 0 ∧
      ∀ j, ∃ (Δ : K) (A : Matrix (Fin b₀) (Fin b₀) K),
        Δ = ((normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x) * E j).det ∧ Δ ≠ 0 ∧
        (normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x) * A +
          (normalAffineBatchTheta (b₀ := b₀) (f := f) batch (g j)).map (eval x) * P =
            L j * (normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x) ∧
        (∀ i, Function.Injective (fixedPBatchPencil (Δ • P) (Δ * lam j i) (Δ • A)).mulVec) ∧
        Function.Injective (fixedPDirectnessMatrix (Δ • P) (Δ * lam j ·) (Δ • A)).mulVec ∧
        ((Δ • A) - Δ • A₁).charpoly.Separable := by
  classical
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  choose w hwZ hwT using fun j =>
    normalAffineBatch_prescribe_center (f := f) batch (g j) (Z₀ j) (Θ₀ j)
  choose J hJ hValid using fun j =>
    fixedP_section_admissible_guard P (lam j) (L j) A₁ (A₀ j) (E j)
      (normalAffineBatchZ (f := f) (D := D) batch (g j))
      (normalAffineBatchTheta (b₀ := b₀) (f := f) batch (g j))
      (w j) (by rw [hwZ]; exact hPiv j) (by rw [hwZ,hwT]; exact hEq j)
      (hRank j) (hDirect j) (hSpec j)
  have hp : Q * ∏ j, J j ≠ 0 := mul_ne_zero hQ (Finset.prod_ne_zero_iff.mpr (fun j _ => hJ j))
  obtain ⟨x,hx⟩ : ∃ x, eval x (Q * ∏ j, J j) ≠ 0 := by
    by_contra! hn
    exact hp (MvPolynomial.funext fun x => (hn x).trans (map_zero _).symm)
  simp only [map_mul,map_prod] at hx
  exact ⟨x,left_ne_zero_of_mul hx,fun j =>
    hValid j x ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)) j (Finset.mem_univ j))⟩

#print axioms normalAffine_sameP_Q_safe_all_batches
end RectangularH3.SharedSpine
