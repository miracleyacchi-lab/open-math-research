import ProjectivePolynomialMotion132

/-! The actual support velocity descends from labelled words to the
moving support plane P and takes values in W/P. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K : Type*} [Field K]

private theorem unique_velocity_factor132 {X Y : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (A B : X →ₗ[K] Y) (h : LinearMap.ker A ≤ LinearMap.ker ((LinearMap.range A).mkQ.comp B)) :
    ∃! D : LinearMap.range A →ₗ[K] (Y ⧸ LinearMap.range A),
      D.comp A.rangeRestrict = (LinearMap.range A).mkQ.comp B := by
  let q := (LinearMap.range A).mkQ.comp B
  have hsur := LinearMap.range_eq_top.mp A.range_rangeRestrict
  obtain ⟨r,hr⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let D := q.comp r
  have H : D.comp A.rangeRestrict = q := by
    apply LinearMap.ext
    intro x
    have h1 : A.rangeRestrict (r (A.rangeRestrict x)) = A.rangeRestrict x :=
      DFunLike.congr_fun hr (A.rangeRestrict x)
    have hx : r (A.rangeRestrict x)-x ∈ LinearMap.ker A := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub,sub_eq_zero]
      exact congrArg (fun y : LinearMap.range A => (y : Y)) h1
    have h2 := LinearMap.mem_ker.mp (h hx)
    change q (r (A.rangeRestrict x)-x)=0 at h2
    rw [map_sub,sub_eq_zero] at h2
    exact h2
  refine ⟨D,H,?_⟩
  intro S hS
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hsur y
  exact DFunLike.congr_fun (hS.trans H.symm) x

variable {H R V : Type*} {C : R → Type*}
  [Fintype H] [Fintype R] [Fintype V] [∀ i, Fintype (C i)]

private def wordNumerator132 (B : (i : R) → C i → V → K)
    (f : Matrix ((i : R) × C i) Unit K[X]) : Matrix V R K[X] :=
  Matrix.of fun v i => ∑ j, Polynomial.C (B i j v) * f ⟨i,j⟩ ()

omit [Fintype H] [Fintype R] [Fintype V] in
private theorem word_at132 (B : (i : R) → C i → V → K)
    (N : Matrix ((i : R) × C i) Unit K[X]) (t : K) :
    atParam (wordNumerator132 B N) t = pairValues B (atParam N t) := by
  apply Matrix.ext
  intro v i
  simp [wordNumerator132,pairValues,atParam,Polynomial.eval_finsetSum]

omit [Fintype H] [Fintype R] [Fintype V] in
private theorem word_coeff132 (B : (i : R) → C i → V → K)
    (N : Matrix ((i : R) × C i) Unit K[X]) (n : ℕ) :
    pCoeff n (wordNumerator132 B N) = pairValues B (pCoeff n N) := by
  apply Matrix.ext
  intro v i
  simp [wordNumerator132,pairValues,pCoeff,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]

omit [Fintype H] [Fintype R] [Fintype V] in
private theorem word_add_scale132 (B : (i : R) → C i → V → K)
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

omit [Fintype H] [Fintype R] [Fintype V] in
private theorem word_scale132 (B : (i : R) → C i → V → K)
    (N : Matrix ((i : R) × C i) Unit K) (d : K) :
    pairValues B (d • N) = d • pairValues B N := by
  apply Matrix.ext
  intro v i
  simp only [pairValues,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,mul_comm (B i j v) d,mul_assoc]

/-- Every admissible actual word velocity determines a *unique* linear
support velocity P→W/P. The proof uses the same physical fixed-pair
arc, and only takes the further maxima where the Gale rank is maximal. -/
theorem actual_support_descent132 [Infinite K]
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f g : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hSupport : ∀ (Λ : Matrix H R K) (f' : Matrix ((i : R) × C i) Unit K), Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank = (fixedPairGale B Γ).rank →
      fixedPairGale B Λ * f' = 0 →
      (pairValues B f').rank ≤ (pairValues B f).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (hg : ∀ h, (fun v => (fixedPairGale B Γ * g) (h,v) ()) ∈ Support131 B f) :
    ∃! D : Support131 B f →ₗ[K] ((V → K) ⧸ Support131 B f),
      D.comp (pairValues B f).mulVecLin.rangeRestrict =
        (Support131 B f).mkQ.comp (pairValues B g).mulVecLin := by
  classical
  obtain ⟨Δ,hΔ⟩ := (word_velocity_iff131 B Γ f g).mpr hg
  obtain ⟨N,d,q,hd,hq,hN0,hN1,hArc⟩ := actual_fixed_pair_gale_arc B Γ Δ f g hΓ
    (fun t ht => hmax (Γ+t • Δ) ht) hf hΔ
  obtain ⟨s,hs,hlo⟩ := polynomial_arc_rank_at_least
    (affineLine (fixedPairGale B Γ) (fixedPairGale B Δ))
  let A := wordNumerator132 B N
  have hA0 : atParam A 0 = pairValues B f := by
    rw [← coeff_zero_matrix132]
    exact (word_coeff132 B N 0).trans (congrArg (pairValues B) hN0)
  have hA1 : pCoeff 1 A = d.coeff 1 • pairValues B f + pairValues B g := by
    change pCoeff 1 (wordNumerator132 B N) = _
    rw [word_coeff132,hN1,word_add_scale132]
  have hh : ∀ t, (q*s).eval t ≠ 0 → (atParam A t).rank ≤ (atParam A 0).rank := by
    intro t ht
    rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
    obtain ⟨hdt,hΓt,hKt⟩ := hArc t ht.1
    have hlow := hlo t ht.2
    rw [atParam_line',atParam_line',zero_smul,add_zero,← fixedPairGale_line] at hlow
    have hm := (hmax (Γ+t • Δ) hΓt).antisymm hlow
    have hu := hSupport _ _ hΓt hm hKt
    rw [hA0]
    change (atParam (wordNumerator132 B N) t).rank ≤ _
    rw [word_scale132,rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hdt))] at hu
    simpa only [word_at132] using hu
  have hqS : (q*s).eval 0 ≠ 0 := by simp [hq,hs]
  have hrel := polynomial_first_coeff_maps_relations132 A (q*s) hqS hh
  rw [hA0,hA1] at hrel
  apply unique_velocity_factor132
  intro x hx
  have Hx := hrel hx
  have hx0 := LinearMap.mem_ker.mp hx
  have hscale : (d.coeff 1 • pairValues B f).mulVecLin x = 0 := by
    change (d.coeff 1 • pairValues B f) *ᵥ x = 0
    rw [Matrix.smul_mulVec,show pairValues B f *ᵥ x=0 from hx0,smul_zero]
  change (d.coeff 1 • pairValues B f + pairValues B g).mulVecLin x ∈ Support131 B f at Hx
  rw [Matrix.mulVecLin_add,LinearMap.add_apply,hscale,zero_add] at Hx
  apply LinearMap.mem_ker.mpr
  change (Support131 B f).mkQ ((pairValues B g).mulVecLin x) = 0
  exact LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])

#print axioms actual_support_descent132
end
end RectangularH3.Projective
