import X2NearCompensationChart1237

namespace RectangularH3.X2

open Matrix MvPolynomial
open scoped BigOperators

variable {r b m n d : ℕ} {K : Type*} [Field K]

abbrev NearPairPivot1237 (b m n : ℕ) := Fin b ↪ (Fin m ⊕ Fin n)
abbrev NearCompExtra1237 (b m n d : ℕ) :=
  Fin d × NearPairPivot1237 b m n × (Fin m ⊕ Fin n)

/-- In one affine chart, all pivot choices contribute formal compensation
columns. Their sum is still exact; the coordinates for the unused
charts may be set to zero at each local witness. -/
noncomputable def nearUniversalCompensation1237 (p : Fin m → Fin r)
    (pn : Fin n → Fin r) (l : Fin d) (j : Fin m ⊕ Fin n) :
    MvPolynomial (Sum (Fin r × Fin b) (NearCompExtra1237 b m n d)) K := by
  classical
  let F : Matrix (Fin b) (Fin m ⊕ Fin n)
      (MvPolynomial (Sum (Fin r × Fin b) (NearCompExtra1237 b m n d)) K) :=
    (nearCompensationRaw1237 (K:=K) p pn).map (rename Sum.inl)
  exact ∑ pick : NearPairPivot1237 b m n,
    (physicalKernelNumerator0203 F pick).mulVec (fun k => X (Sum.inr (l,pick,k))) j

theorem near_universal_compensation_reads1237 (p : Fin m → Fin r)
    (pn : Fin n → Fin r) (y : Fin r → Fin b → K)
    (t : NearCompExtra1237 b m n d → K) (l : Fin d) :
    (fun j => eval (Sum.elim (fun a => y a.1 a.2) t)
        (nearUniversalCompensation1237 p pn l j)) =
    ∑ pick : NearPairPivot1237 b m n,
      (physicalKernelNumerator0203 (nearCompensationActual1237 y p pn) pick).mulVec
        (fun k => t (l,pick,k)) := by
  classical
  funext j
  let F := (nearCompensationRaw1237 (K:=K) p pn).map
    (rename (Sum.inl : Fin r × Fin b → Sum (Fin r × Fin b) (NearCompExtra1237 b m n d)))
  let u : Sum (Fin r × Fin b) (NearCompExtra1237 b m n d) → K :=
    Sum.elim (fun a => y a.1 a.2) t
  have hf : F.map (eval u) = nearCompensationActual1237 y p pn := by
    ext i k
    change eval u (rename Sum.inl (X (k.elim p pn,i))) = _
    rw [rename_X,eval_X]
    rfl
  simp only [nearUniversalCompensation1237, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro pick _
  have he := RingHom.map_mulVec (eval u) (physicalKernelNumerator0203 F pick)
    (fun k => X (Sum.inr (l,pick,k))) j
  have hv : (eval u : MvPolynomial (Sum (Fin r × Fin b) (NearCompExtra1237 b m n d)) K → K) ∘
      (fun k => X (Sum.inr (l,pick,k))) = fun k => t (l,pick,k) := by
    funext k
    change eval u (X (Sum.inr (l,pick,k))) = _
    rw [eval_X]
    rfl
  rw [hv, physical_kernel_numerator_eval0203, hf] at he
  exact he

/-- The weights from the universal chart cancel on every evaluation,
including off the individual pivot opens. -/
theorem near_universal_compensation_cancels1237 (p : Fin m → Fin r)
    (pn : Fin n → Fin r) (y : Fin r → Fin b → K)
    (t : NearCompExtra1237 b m n d → K) (l : Fin d) :
    (nearCompensationActual1237 y p pn).mulVec
      (fun j => eval (Sum.elim (fun a => y a.1 a.2) t)
        (nearUniversalCompensation1237 p pn l j)) = 0 := by
  classical
  rw [near_universal_compensation_reads1237]
  let A := nearCompensationActual1237 y p pn
  change A.mulVecLin (∑ pick : NearPairPivot1237 b m n,
    (physicalKernelNumerator0203 A pick).mulVec (fun k => t (l,pick,k))) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro pick _
  change A.mulVec ((physicalKernelNumerator0203 A pick).mulVec (fun k => t (l,pick,k))) = 0
  rw [Matrix.mulVec_mulVec,physical_kernel_columns_vanish0203,Matrix.zero_mulVec]

theorem near_universal_compensation_lift1237 (p : Fin m → Fin r)
    (pn : Fin n → Fin r) (y : Fin r → Fin b → K)
    (pick : NearPairPivot1237 b m n)
    (hp : ((nearCompensationActual1237 y p pn).submatrix id pick).det ≠ 0)
    (w : Fin d → Fin m → K) (v : Fin d → Fin n → K)
    (hCancel : ∀ l i, (∑ j, w l j * y (p j) i) + ∑ j, v l j * y (pn j) i = 0) :
    ∃ t : NearCompExtra1237 b m n d → K, ∀ l,
      (fun j => eval (Sum.elim (fun a => y a.1 a.2) t)
        (nearUniversalCompensation1237 p pn l j)) = Sum.elim (w l) (v l) := by
  classical
  obtain ⟨u,hu⟩ := near_compensation_raw_lift1237 y p pn pick hp w v hCancel
  refine ⟨fun q => if q.2.1 = pick then u q.1 q.2.2 else 0, ?_⟩
  intro l
  rw [near_universal_compensation_reads1237, Finset.sum_eq_single pick]
  · have h := hu l
    rw [physical_kernel_numerator_eval0203, near_compensation_bank_eval1237] at h
    simpa using h
  · intro e _ he
    simp only [if_neg he]
    exact Matrix.mulVec_zero _
  · simp

#print axioms near_universal_compensation_reads1237
#print axioms near_universal_compensation_cancels1237
#print axioms near_universal_compensation_lift1237
end RectangularH3.X2
