import CoreFanMotionGaleArc291

/-! True motion on the fixed-pair third quotient and row-coordinate criterion for its admissible velocities. -/
namespace RectangularH3.Projective.MotionLift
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
end RectangularH3.Projective.MotionLift

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K H R V : Type*} [Field K] {C : R → Type*}
  [Fintype R] [∀ i, Fintype (C i)]

def Support131 (B : (i : R) → C i → V → K)
    (f : Matrix ((i : R) × C i) Unit K) : Submodule K (V → K) :=
  LinearMap.range (pairValues B f).mulVecLin

/-- A vector of Gale rows is generated by one genuine Δ if and only if
each of its rows lies in the span of the original marked word. -/
theorem row_support_iff131 (B : (i : R) → C i → V → K)
    (f : Matrix ((i : R) × C i) Unit K) (u : Matrix (H × V) Unit K) :
    (∃ Δ : Matrix H R K, fixedPairGale B Δ * f = u) ↔
    (∀ h, (fun v => u (h,v) ()) ∈ Support131 B f) := by
  have readout (Δ : Matrix H R K) (h : H) (v : V) :
      (pairValues B f).mulVecLin (fun i => Δ h i) v =
        (fixedPairGale B Δ * f) (h,v) () := by
    rw [fixedPairGale_row,Matrix.mulVecLin_apply,Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    rfl
  constructor
  · rintro ⟨Δ,rfl⟩ h
    exact ⟨fun i => Δ h i,funext (readout Δ h)⟩
  · intro h
    choose w hw using h
    let Δ : Matrix H R K := Matrix.of w
    refine ⟨Δ,?_⟩
    ext hv j
    rcases hv with ⟨h,v⟩
    cases j
    rw [← readout Δ h v]
    exact congrFun (hw h) v

/-- Characterization of the allowable word velocity with no artificial
coordinate restrictions on the moving Gale coefficients. -/
theorem word_velocity_iff131 (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f g : Matrix ((i : R) × C i) Unit K) :
    (∃ Δ : Matrix H R K, fixedPairGale B Δ * f + fixedPairGale B Γ * g = 0) ↔
    (∀ h, (fun v => (fixedPairGale B Γ * g) (h,v) ()) ∈ Support131 B f) := by
  have hneg (u : Matrix (H × V) Unit K) (h : H) :
      (fun v => (-u) (h,v) ()) = -(fun v => u (h,v) ()) := rfl
  convert row_support_iff131 B f (-(fixedPairGale B Γ * g)) using 1
  · exact exists_congr (fun _ => eq_neg_iff_add_eq_zero.symm)
  · apply forall_congr'
    intro h
    rw [hneg,Submodule.neg_mem_iff]

variable [Fintype H] [Fintype V]

/-- Projecting the genuine first-order kernel system onto the word direction
has precisely the range described by the support-row condition. Any such
direction is integrated on an actual third-quotient conormal arc. -/
theorem support_word_third_arc131 [DecidableEq R]
    (B : (i : R) → C i → V → K)
    (Kpair : R → Submodule K (V → K)) (hB : ∀ i j, B i j ∈ Kpair i)
    (Γ : Matrix H R K) (f g : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (hg : ∀ h, (fun v => (fixedPairGale B Γ * g) (h,v) ()) ∈ Support131 B f) :
    ∃ (Δ : Matrix H R K) (N : Matrix ((i : R) × C i) Unit K[X]) (d q : K[X]),
      d.eval 0 = 1 ∧ q.eval 0 ≠ 0 ∧ pCoeff 0 N = f ∧
      pCoeff 1 N = d.coeff 1 • f + g ∧
      ∀ t, q.eval t ≠ 0 → d.eval t ≠ 0 ∧
        finrank K (galeThird (Γ+t • Δ)) + Fintype.card H = Fintype.card R ∧
        ∃! T : galeThird (Γ+t • Δ) →ₗ[K] (V → K),
          (∀ i v, T (galeMark (Γ+t • Δ) i) v =
            pairValues B ((d.eval t)⁻¹ • atParam N t) v i) ∧
          (∀ i, T (galeMark (Γ+t • Δ) i) ∈ Kpair i) := by
  obtain ⟨Δ,hΔ⟩ := (word_velocity_iff131 B Γ f g).mpr hg
  obtain ⟨N,d,q,hd,hq,h0,h1,harc⟩ := actual_arc_third_conormal B Kpair hB Γ Δ f g hΓ
    (fun t ht => hmax (Γ+t • Δ) ht) hf hΔ
  exact ⟨Δ,N,d,q,hd,hq,h0,h1,harc⟩

#print axioms row_support_iff131
#print axioms word_velocity_iff131
#print axioms support_word_third_arc131
end
end RectangularH3.Projective.MotionLift
