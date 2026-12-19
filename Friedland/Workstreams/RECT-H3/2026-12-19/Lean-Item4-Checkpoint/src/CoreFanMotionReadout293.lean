import CoreFanMotionThird292

/-! Construct the single polynomial word used by the border-motion
argument from the fixed-pair Gale arc, with actual pair readout. -/
namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K H R V : Type*} [Field K] {C : R → Type*}
  [Fintype R] [∀ i, Fintype (C i)]

def gaugeWordNumerator293 (B : (i : R) → C i → V → K)
    (N : Matrix ((i : R) × C i) Unit K[X]) : Matrix V R K[X] :=
  Matrix.of fun v i => ∑ j, Polynomial.C (B i j v) * N ⟨i,j⟩ ()

omit [Fintype R] in
theorem gauge_word_at293 (B : (i : R) → C i → V → K)
    (N : Matrix ((i : R) × C i) Unit K[X]) (t : K) :
    atParam (gaugeWordNumerator293 B N) t = pairValues B (atParam N t) := by
  apply Matrix.ext
  intro v i
  simp [gaugeWordNumerator293,pairValues,atParam,Polynomial.eval_finsetSum]

omit [Fintype R] in
theorem gauge_word_coeff293 (B : (i : R) → C i → V → K)
    (N : Matrix ((i : R) × C i) Unit K[X]) (n : ℕ) :
    pCoeff n (gaugeWordNumerator293 B N) = pairValues B (pCoeff n N) := by
  apply Matrix.ext
  intro v i
  simp [gaugeWordNumerator293,pairValues,pCoeff,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]

omit [Fintype R] in
theorem gauge_word_add_scale293 (B : (i : R) → C i → V → K)
    (N M : Matrix ((i : R) × C i) Unit K) (d : K) :
    pairValues B (d • N + M) = d • pairValues B N + pairValues B M := by
  apply Matrix.ext
  intro v i
  simp only [pairValues,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,mul_comm (B i j v) d,mul_assoc]

variable [Fintype H] [Fintype V]

/-- A single genuine Gale word numerator realizes the admissible derivative
at the same marks; no independently selected moving support representatives. -/
theorem actual_polynomial_word_of_gale_velocity293
    (B : (i : R) → C i → V → K)
    (Γ : Matrix H R K) (f g : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank=Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank=Fintype.card H →
      (fixedPairGale B Λ).rank≤(fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ*f=0)
    (hg : ∀ h, (fun v => (fixedPairGale B Γ*g) (h,v) ()) ∈ Support131 B f) :
    ∃ (Δ : Matrix H R K) (N : Matrix ((i : R) × C i) Unit K[X]) (d q : K[X]),
      let W := gaugeWordNumerator293 B N
      d.eval 0=1 ∧ q.eval 0≠0 ∧
      atParam W 0=pairValues B f ∧
      pCoeff 1 W=d.coeff 1 • pairValues B f+pairValues B g ∧
      ∀ t : K, q.eval t≠0 →
        d.eval t≠0 ∧ (Γ+t • Δ).rank=Fintype.card H ∧
        fixedPairGale B (Γ+t • Δ) * ((d.eval t)⁻¹ • atParam N t)=0 ∧
        atParam W t=pairValues B (atParam N t) := by
  obtain ⟨Δ,hΔ⟩ := (word_velocity_iff131 B Γ f g).mpr hg
  obtain ⟨N,d,q,hd,hq,h0,h1,hArc⟩ := actual_fixed_pair_gale_arc B Γ Δ f g
    hΓ (fun t ht => hmax (Γ+t • Δ) ht) hf hΔ
  refine ⟨Δ,N,d,q,hd,hq,?_,?_,fun t ht => ?_⟩
  · rw [← coeff_zero_matrix132,gauge_word_coeff293,h0]
  · rw [gauge_word_coeff293,h1,gauge_word_add_scale293]
  · exact ⟨(hArc t ht).1,(hArc t ht).2.1,(hArc t ht).2.2,gauge_word_at293 B N t⟩

#print axioms actual_polynomial_word_of_gale_velocity293
end
end RectangularH3.Projective.MotionLift
