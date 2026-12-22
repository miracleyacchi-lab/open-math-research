import X2PhysicalKernelPivot0203

namespace RectangularH3.X2

open Matrix MvPolynomial
open scoped BigOperators

variable {r b m n d : ℕ} {K : Type*} [Field K]

/-- The true two banks of marked second factors in the native cancellation
identity. Repeated incidences use the same physical variable `(point,coord)`. -/
noncomputable def nearCompensationRaw1237 (p : Fin m → Fin r) (pn : Fin n → Fin r) :
    Matrix (Fin b) (Fin m ⊕ Fin n) (MvPolynomial (Fin r × Fin b) K) :=
  fun i j => X (j.elim p pn,i)

def nearCompensationActual1237 (y : Fin r → Fin b → K)
    (p : Fin m → Fin r) (pn : Fin n → Fin r) :
    Matrix (Fin b) (Fin m ⊕ Fin n) K :=
  fun i j => y (j.elim p pn) i

theorem near_compensation_bank_eval1237 (y : Fin r → Fin b → K)
    (p : Fin m → Fin r) (pn : Fin n → Fin r) :
    (nearCompensationRaw1237 (K:=K) p pn).map (eval (fun t => y t.1 t.2)) =
      nearCompensationActual1237 y p pn := by
  ext i j
  change eval (fun t : Fin r × Fin b => y t.1 t.2) (X (j.elim p pn,i)) = _
  rw [eval_X]
  rfl

theorem near_compensation_coords1237 (y : Fin r → Fin b → K)
    (p : Fin m → Fin r) (pn : Fin n → Fin r)
    (w : Fin m → K) (v : Fin n → K) (i : Fin b) :
    (nearCompensationActual1237 y p pn).mulVec (Sum.elim w v) i =
      (∑ j, w j * y (p j) i) + ∑ j, v j * y (pn j) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, nearCompensationActual1237, Sum.elim_inl,
    Sum.elim_inr, mul_comm]

/-- Any physical compensation satisfying the original all-coordinate
equation lifts to the fixed pivot raw chart, if that actual bank has a
nonvanishing physical pivot. No equality of independently chosen marks
is inferred. -/
theorem near_compensation_raw_lift1237 (y : Fin r → Fin b → K)
    (p : Fin m → Fin r) (pn : Fin n → Fin r) (pick : Fin b ↪ (Fin m ⊕ Fin n))
    (hp : ((nearCompensationActual1237 y p pn).submatrix id pick).det ≠ 0)
    (w : Fin d → Fin m → K) (v : Fin d → Fin n → K)
    (hCancel : ∀ l i, (∑ j, w l j * y (p j) i) + ∑ j, v l j * y (pn j) i = 0) :
    ∃ t : Fin d → (Fin m ⊕ Fin n) → K, ∀ l,
      ((physicalKernelNumerator0203 (nearCompensationRaw1237 (K:=K) p pn) pick).map
        (eval (fun j => y j.1 j.2))).mulVec (t l) = Sum.elim (w l) (v l) := by
  let A := nearCompensationActual1237 y p pn
  have hread : (physicalKernelNumerator0203 (nearCompensationRaw1237 (K:=K) p pn) pick).map
        (eval (fun j => y j.1 j.2)) = physicalKernelNumerator0203 A pick := by
    rw [physical_kernel_numerator_eval0203, near_compensation_bank_eval1237]
  have hR := physical_kernel_numerator_range0203 A pick hp
  have hEach (l : Fin d) : Sum.elim (w l) (v l) ∈
      LinearMap.range (physicalKernelNumerator0203 A pick).mulVecLin := by
    rw [hR]
    change A.mulVec (Sum.elim (w l) (v l)) = 0
    funext i
    exact (near_compensation_coords1237 y p pn (w l) (v l) i).trans (hCancel l i)
  choose t ht using hEach
  exact ⟨t,fun l => by rw [hread]; exact ht l⟩

#print axioms near_compensation_raw_lift1237
end RectangularH3.X2
