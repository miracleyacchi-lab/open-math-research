import SharedSpineFixedPAdmissibleCenterRelink1159

namespace RectangularH3.SharedSpine
open Matrix LinearMap Module
variable {K V D I : Type*} [Field K] [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

omit [Fintype D] [DecidableEq D] in
/-- The literal stacked pencil matrix is the actual pair of linear maps in
the chosen finite coordinate frames. -/
theorem fixedPBatchPencil_mulVec_components (P : Matrix D V K) (l : K)
    (A : Matrix V V K) (v : V → K) :
    fixedPBatchPencil P l A *ᵥ v = Sum.elim (A *ᵥ v - l • v) (P *ᵥ v) := by
  classical
  funext r
  rcases r with j | j
  · change ((A-l • (1 : Matrix V V K))*ᵥ v) j = (A*ᵥ v-l • v) j
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  · rfl

/-- Transfer the exact full-rank and entire-dual directness properties
of the original fixed-P family to the very matrices used by the guard. -/
theorem fixedP_reference_coordinate_readback
    (P : (V → K) →ₗ[K] D → K) (A : (V → K) →ₗ[K] V → K) (lam : I → K)
    (hR : ∀ i, Function.Injective (fun v => (A v-lam i • v,P v)))
    (hD : ∀ (z : I → Dual K (V → K)) (t : I → Dual K (D → K)),
      (∀ i v, z i (A v - lam i • v) + t i (P v) = 0) →
      (∑ i, z i) = 0 → z = 0 ∧ t = 0) :
    (∀ i, Function.Injective (fixedPBatchPencil P.toMatrix' (lam i) A.toMatrix').mulVec) ∧
      Function.Injective (fixedPDirectnessMatrix P.toMatrix' lam A.toMatrix').mulVec := by
  classical
  have hc (i : I) (v : V → K) :
      fixedPBatchPencil P.toMatrix' (lam i) A.toMatrix' *ᵥ v =
        Sum.elim (A v-lam i • v) (P v) := by
    rw [fixedPBatchPencil_mulVec_components]
    change Sum.elim (A.toMatrix'.toLin' v - lam i • v) (P.toMatrix'.toLin' v) = _
    simp
  constructor
  · intro i v w h
    apply hR i
    rw [hc, hc] at h
    exact Prod.ext (funext fun j => congrFun h (.inl j)) (funext fun j => congrFun h (.inr j))
  · rw [fixedPDirectnessMatrix_injective_iff]
    intro n hn hsum
    let z (i : I) : Dual K (V → K) := Fintype.linearCombination K (fun j => n i (.inl j))
    let t (i : I) : Dual K (D → K) := Fintype.linearCombination K (fun j => n i (.inr j))
    have hz (i : I) (v : V → K) : z i v = (fun j => n i (.inl j)) ⬝ᵥ v := by
      simp only [z,Fintype.linearCombination_apply,dotProduct,smul_eq_mul,mul_comm]
    have ht (i : I) (v : D → K) : t i v = (fun j => n i (.inr j)) ⬝ᵥ v := by
      simp only [t,Fintype.linearCombination_apply,dotProduct,smul_eq_mul,mul_comm]
    have hEq (i : I) (v : V → K) : z i (A v-lam i • v) + t i (P v) = 0 := by
      have h := (Matrix.dotProduct_mulVec (n i)
        (fixedPBatchPencil P.toMatrix' (lam i) A.toMatrix') v)
      rw [hc, ← transpose_transpose (fixedPBatchPencil P.toMatrix' (lam i) A.toMatrix'),
        Matrix.vecMul_transpose, hn] at h
      rw [hz,ht]
      simpa [dotProduct,Fintype.sum_sum_type] using h
    have hZ : (∑ i, z i) = 0 := by
      apply LinearMap.pi_ext
      intro j a
      simp only [LinearMap.sum_apply,LinearMap.zero_apply,z,Fintype.linearCombination_apply_single,
        smul_eq_mul, ← Finset.mul_sum, hsum, mul_zero]
    obtain ⟨hz0,ht0⟩ := hD z t hEq hZ
    funext i j
    cases j with
    | inl j =>
      have h := LinearMap.congr_fun (congrFun hz0 i) (Pi.single j 1)
      simpa [z,Fintype.linearCombination_apply_single] using h
    | inr j =>
      have h := LinearMap.congr_fun (congrFun ht0 i) (Pi.single j 1)
      simpa [t,Fintype.linearCombination_apply_single] using h

#print axioms fixedP_reference_coordinate_readback
end RectangularH3.SharedSpine
