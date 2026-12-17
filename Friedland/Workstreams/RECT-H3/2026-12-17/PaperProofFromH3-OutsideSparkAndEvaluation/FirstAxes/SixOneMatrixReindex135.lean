import SixOneDisjointCycles134
import SixOneShiftCycles134

/-! Transport the literal polynomial matrix, not only its rank or products,
through the witnessed cycle coordinates of the actual shift. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix Polynomial
noncomputable section

variable {F : Type*} [Field F]
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem binH_submatrix_conjugate
    (E : I ≃ J) (σ : Equiv.Perm I) (τ : Equiv.Perm J)
    (h : ∀ i, E (σ i)=τ (E i)) (u : J → F) (e : J → ℕ) :
    (binH τ u e).submatrix E E = binH σ (u ∘ E) (e ∘ E) := by
  ext i j
  simp only [Matrix.submatrix_apply,binH_entry,Function.comp_apply,← h,E.injective.eq_iff]

variable [Fintype I] [Fintype J]

theorem binH_det_conjugate
    (E : I ≃ J) (σ : Equiv.Perm I) (τ : Equiv.Perm J)
    (h : ∀ i, E (σ i)=τ (E i)) (u : J → F) (e : J → ℕ) :
    (binH τ u e).det = (binH σ (u ∘ E) (e ∘ E)).det := by
  rw [← binH_submatrix_conjugate E σ τ h, Matrix.det_submatrix_equiv_self]

/-- Actual additive shift on the entire six-dimensional third quotient. -/
theorem binH_six_shift_det (v : Fin 6) (u : Fin 6 → F) (e : Fin 6 → ℕ) :
    (binH (Equiv.addRight v) u e).det =
      ∏ j : Fin (Nat.gcd 6 v.val),
        (binH (finRotate (6 / Nat.gcd 6 v.val))
          (fun i => u (exactCycle6 v (i,j))) (fun i => e (exactCycle6 v (i,j)))).det := by
  have h (i : cycleLabels 6 v.val) :
      exactCycle6 v (cycleRotate 6 v.val i) = (Equiv.addRight v) (exactCycle6 v i) :=
    DFunLike.congr_fun (exactCycle6_conj v) i
  rw [binH_det_conjugate (exactCycle6 v) (cycleRotate 6 v.val) (Equiv.addRight v) h]
  exact binH_disjoint_cycles_det _ (fun j i => u (exactCycle6 v (i,j)))
    (fun j i => e (exactCycle6 v (i,j)))

/-- Actual additive shift on the entire seven-dimensional third quotient. -/
theorem binH_seven_shift_det (v : Fin 7) (u : Fin 7 → F) (e : Fin 7 → ℕ) :
    (binH (Equiv.addRight v) u e).det =
      ∏ j : Fin (Nat.gcd 7 v.val),
        (binH (finRotate (7 / Nat.gcd 7 v.val))
          (fun i => u (exactCycle7 v (i,j))) (fun i => e (exactCycle7 v (i,j)))).det := by
  have h (i : cycleLabels 7 v.val) :
      exactCycle7 v (cycleRotate 7 v.val i) = (Equiv.addRight v) (exactCycle7 v i) :=
    DFunLike.congr_fun (exactCycle7_conj v) i
  rw [binH_det_conjugate (exactCycle7 v) (cycleRotate 7 v.val) (Equiv.addRight v) h]
  exact binH_disjoint_cycles_det _ (fun j i => u (exactCycle7 v (i,j)))
    (fun j i => e (exactCycle7 v (i,j)))

#print axioms binH_submatrix_conjugate
#print axioms binH_six_shift_det
#print axioms binH_seven_shift_det
end
end RectangularH3.FirstAxes.SixOne
