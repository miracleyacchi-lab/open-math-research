import ProjectiveFixedPairGale130

/-! A right-kernel point of the fixed-pair Gale map gives an actual third-axis
linear conormal on the coefficient quotient. This does not require fixing
a basis on every moving quotient. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K H R V : Type*} [Field K] [Fintype H] [Fintype R] [Fintype V]
  {C : R → Type*} [∀ i, Fintype (C i)]

def galeRelation (Γ : Matrix H R K) : Submodule K (R → K) :=
  LinearMap.range Γ.transpose.mulVecLin

abbrev galeThird (Γ : Matrix H R K) :=
  (R → K) ⧸ galeRelation Γ

def galeMark [DecidableEq R] (Γ : Matrix H R K) (i : R) : galeThird Γ :=
  (galeRelation Γ).mkQ (Pi.single i 1)

def pairValues (B : (i : R) → C i → V → K) (f : Matrix ((i : R) × C i) Unit K) :
    Matrix V R K :=
  Matrix.of fun v i => ∑ j, B i j v * f ⟨i,j⟩ ()

omit [Fintype H] [Fintype R] [Fintype V] in
theorem pairValues_in_annihilator
    (B : (i : R) → C i → V → K) (f : Matrix ((i : R) × C i) Unit K)
    (Kpair : R → Submodule K (V → K))
    (hB : ∀ i j, B i j ∈ Kpair i) (i : R) :
    (pairValues B f).col i ∈ Kpair i := by
  classical
  have he : (pairValues B f).col i = ∑ j, f ⟨i,j⟩ () • B i j := by
    ext v
    simp only [pairValues,Matrix.col_apply,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [he]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hB i j))

omit [Fintype H] [Fintype V] in
private theorem gale_row_iff (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K) :
    fixedPairGale B Γ * f = 0 ↔ pairValues B f * Γ.transpose = 0 := by
  have he (h : H) (v : V) :
      (fixedPairGale B Γ * f) (h,v) () = (pairValues B f * Γ.transpose) v h := by
    rw [fixedPairGale_row]
    simp only [Matrix.mul_apply, pairValues, Matrix.of_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · intro hk
    ext v h
    rw [← he,hk]
    rfl
  · intro hk
    ext hv j
    rcases hv with ⟨h,v⟩
    cases j
    rw [he,hk]
    rfl

theorem gale_mark_dimension (Γ : Matrix H R K) :
    finrank K (galeThird Γ) + Γ.rank = Fintype.card R := by
  have h := (galeRelation Γ).finrank_quotient_add_finrank
  change finrank K (galeThird Γ) + Γ.transpose.rank = finrank K (R → K) at h
  rwa [Matrix.rank_transpose,Module.finrank_pi] at h

omit [Fintype V] in
/-- Literal coefficient equations and third-quotient descent are equivalent.
The extension is unique since the coordinate marks generate the quotient. -/
theorem actual_conormal_iff [DecidableEq R] (B : (i : R) → C i → V → K)
    (Γ : Matrix H R K) (f : Matrix ((i : R) × C i) Unit K) :
    fixedPairGale B Γ * f = 0 ↔
      ∃! T : galeThird Γ →ₗ[K] (V → K), ∀ i v, T (galeMark Γ i) v = pairValues B f v i := by
  classical
  let M := pairValues B f
  have hcol : ∀ i v, M.mulVecLin (Pi.single i 1) v = M v i := by
    intro i v
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    rfl
  have hcompare (T : galeThird Γ →ₗ[K] (V → K))
      (h : ∀ i v, T (galeMark Γ i) v = M v i) :
      T.comp (galeRelation Γ).mkQ = M.mulVecLin := by
    apply (Pi.basisFun K R).ext
    intro i
    rw [Pi.basisFun_apply]
    ext v
    change T (galeMark Γ i) v = M.mulVecLin (Pi.single i 1) v
    exact (h i v).trans (hcol i v).symm
  rw [gale_row_iff]
  change M * Γ.transpose = 0 ↔ _
  constructor
  · intro h
    have hm : M.mulVecLin.comp Γ.transpose.mulVecLin = 0 := by
      rw [← Matrix.mulVecLin_mul,h,Matrix.mulVecLin_zero]
    have hk : galeRelation Γ ≤ LinearMap.ker M.mulVecLin :=
      LinearMap.range_le_ker_iff.mpr hm
    let T := (galeRelation Γ).liftQ M.mulVecLin hk
    have hT := (galeRelation Γ).liftQ_mkQ M.mulVecLin hk
    refine ⟨T,?_,?_⟩
    · intro i v
      have hh := congrFun (DFunLike.congr_fun hT (Pi.single i 1)) v
      exact hh.trans (hcol i v)
    · intro S hS
      apply LinearMap.ext
      intro q
      obtain ⟨x,rfl⟩ := (galeRelation Γ).mkQ_surjective q
      exact DFunLike.congr_fun ((hcompare S hS).trans hT.symm) x
  · rintro ⟨T,hT,_⟩
    have hg : (galeRelation Γ).mkQ.comp Γ.transpose.mulVecLin = 0 := by
      apply LinearMap.ext
      intro z
      have hz : Γ.transpose.mulVecLin z ∈ galeRelation Γ := ⟨z,rfl⟩
      change (galeRelation Γ).mkQ (Γ.transpose.mulVecLin z) = 0
      exact LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    have hm : M.mulVecLin.comp Γ.transpose.mulVecLin = 0 := by
      rw [← hcompare T hT,LinearMap.comp_assoc,hg,LinearMap.comp_zero]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply',Matrix.toLin'_apply',Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
    exact hm

/-- Every regular point of a genuine fixed-pair Gale arc now descends to an
actual third-axis conormal of the right dimension, on the *same* points. -/
theorem actual_arc_third_conormal [DecidableEq R] (B : (i : R) → C i → V → K)
    (Kpair : R → Submodule K (V → K)) (hB : ∀ i j, B i j ∈ Kpair i)
    (Γ Δ : Matrix H R K) (f g : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ t : K, (Γ+t • Δ).rank = Fintype.card H →
      (fixedPairGale B (Γ+t • Δ)).rank ≤ (fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (hg : fixedPairGale B Δ * f + fixedPairGale B Γ * g = 0) :
    ∃ (N : Matrix ((i : R) × C i) Unit K[X]) (d q : K[X]),
      d.eval 0 = 1 ∧ q.eval 0 ≠ 0 ∧ pCoeff 0 N = f ∧
      pCoeff 1 N = d.coeff 1 • f + g ∧
      ∀ t, q.eval t ≠ 0 → d.eval t ≠ 0 ∧
        finrank K (galeThird (Γ+t • Δ)) + Fintype.card H = Fintype.card R ∧
        ∃! T : galeThird (Γ+t • Δ) →ₗ[K] (V → K),
          (∀ i v, T (galeMark (Γ+t • Δ) i) v =
            pairValues B ((d.eval t)⁻¹ • atParam N t) v i) ∧
          (∀ i, T (galeMark (Γ+t • Δ) i) ∈ Kpair i) := by
  obtain ⟨N,d,q,hd,hq,h0,h1,hArc⟩ := actual_fixed_pair_gale_arc B Γ Δ f g hΓ hmax hf hg
  refine ⟨N,d,q,hd,hq,h0,h1,fun t ht => ?_⟩
  obtain ⟨htd,hr,hker⟩ := hArc t ht
  obtain ⟨T,hvals,huniq⟩ := (actual_conormal_iff B (Γ+t • Δ) _).mp hker
  refine ⟨htd,?_,T,⟨hvals,?_⟩,fun T' hT' => huniq T' hT'.1⟩
  · simpa only [hr] using gale_mark_dimension (Γ+t • Δ)
  · intro i
    have hv : T (galeMark (Γ+t • Δ) i) = (pairValues B ((d.eval t)⁻¹ • atParam N t)).col i :=
      funext (hvals i)
    rw [hv]
    exact pairValues_in_annihilator B _ Kpair hB i

#print axioms pairValues_in_annihilator
#print axioms gale_mark_dimension
#print axioms actual_conormal_iff
#print axioms actual_arc_third_conormal
end
end RectangularH3.Projective
