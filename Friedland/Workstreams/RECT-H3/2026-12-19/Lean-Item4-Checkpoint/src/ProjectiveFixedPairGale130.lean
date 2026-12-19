import ProjectiveGaleArc130

/-! The adjugate arc is applied to the literal operator of HIGHER §1 on one
fixed list of pair tangent annihilators. A further pivot keeps the coefficient
curve full row rank. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

/-- The base compression is the rank-factorization used by the existing
rank-open theorem; stated independently to avoid private module names
or modification of any verified source. -/
private theorem compression_at_base (A : Matrix I J K) :
    ∃ (P : Matrix (Fin A.rank) I K) (Q : Matrix J (Fin A.rank) K), P * A * Q = 1 := by
  classical
  let S := LinearMap.range A.mulVecLin
  let e : S ≃ₗ[K] (Fin A.rank → K) := (Module.finBasis K S).equivFun
  obtain ⟨l, hl⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨r, hr⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    A.mulVecLin.range_rangeRestrict
  let P := LinearMap.toMatrix' (e.toLinearMap.comp l)
  let Q := LinearMap.toMatrix' (r.comp e.symm.toLinearMap)
  refine ⟨P, Q, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_one]
  change (Matrix.toLin' P).comp ((Matrix.toLin' A).comp (Matrix.toLin' Q)) = _
  unfold P Q
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_apply']
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  have hright : A.mulVecLin.rangeRestrict (r (e.symm x)) = e.symm x :=
    DFunLike.congr_fun hr (e.symm x)
  have hleft : l (S.subtype (e.symm x)) = e.symm x := DFunLike.congr_fun hl (e.symm x)
  have hh : A.mulVecLin (r (e.symm x)) = S.subtype (e.symm x) :=
    congrArg (fun y : S => (y : I → K)) hright
  rw [hh, hleft, e.apply_symm_apply]

theorem genuine_kernel_arc_of_maximal_line (A E : Matrix I J K) (f g : Matrix J Unit K)
    (ok : K → Prop) (hmax : ∀ t : K, ok t → (A+t • E).rank ≤ A.rank)
    (hf : A*f=0) (hg : E*f + A*g=0) :
    ∃ (N : Matrix J Unit K[X]) (d : K[X]), d.eval 0 = 1 ∧
      pCoeff 0 N = f ∧ pCoeff 1 N = d.coeff 1 • f + g ∧
      ∀ t : K, ok t → d.eval t ≠ 0 → (A+t • E) * ((d.eval t)⁻¹ • atParam N t) = 0 := by
  obtain ⟨P,Q,hPQ⟩ := compression_at_base A
  exact genuine_kernel_arc_of_compression A E P Q f g ok hPQ
    (fun t ht => by simpa only [Fintype.card_fin] using hmax t ht) hf hg

variable {H R V : Type*} {C : R → Type*}

/-- Entries of the map from the direct sum of the pair annihilators to the
rows of Gale equations. The column index stays attached to its pair label. -/
def fixedPairGale (B : (i : R) → C i → V → K) (Γ : Matrix H R K) :
    Matrix (H × V) ((i : R) × C i) K :=
  Matrix.of fun hv j => Γ hv.1 j.1 * B j.1 j.2 hv.2

theorem fixedPairGale_line (B : (i : R) → C i → V → K) (Γ Δ : Matrix H R K) (t : K) :
    fixedPairGale B (Γ+t • Δ) = fixedPairGale B Γ + t • fixedPairGale B Δ := by
  ext i j
  simp [fixedPairGale, smul_eq_mul, add_mul, mul_assoc]

variable [Fintype R] [∀ i, Fintype (C i)]

/-- Each readout is the Gale coefficient sum of literal frame expansions,
not a free column associated to the same label. -/
theorem fixedPairGale_row (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K) (h : H) (v : V) :
    (fixedPairGale B Γ * f) (h,v) () =
      ∑ i, Γ h i * (∑ j, B i j v * f ⟨i,j⟩ ()) := by
  classical
  simp only [Matrix.mul_apply, fixedPairGale, Matrix.of_apply, Fintype.sum_sigma,
    Finset.mul_sum, mul_assoc]


variable [Fintype H] [Fintype V]

/-- For every admissible first-order velocity on one fixed pair configuration,
there is an exact arc of conormals of full-row-rank Gale matrices. It is that
arc, not one drawn from a second pair configuration, which carries the
prescribed value and first derivative. -/
theorem actual_fixed_pair_gale_arc (B : (i : R) → C i → V → K) (Γ Δ : Matrix H R K)
    (f g : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ t : K, (Γ+t • Δ).rank = Fintype.card H →
      (fixedPairGale B (Γ+t • Δ)).rank ≤ (fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (hg : fixedPairGale B Δ * f + fixedPairGale B Γ * g = 0) :
    ∃ (N : Matrix ((i : R) × C i) Unit K[X]) (d q : K[X]),
      d.eval 0 = 1 ∧ q.eval 0 ≠ 0 ∧ pCoeff 0 N = f ∧
      pCoeff 1 N = d.coeff 1 • f + g ∧
      ∀ t : K, q.eval t ≠ 0 → d.eval t ≠ 0 ∧ (Γ+t • Δ).rank = Fintype.card H ∧
        fixedPairGale B (Γ+t • Δ) * ((d.eval t)⁻¹ • atParam N t) = 0 := by
  classical
  obtain ⟨N,d,hd,h0,h1,hker⟩ := genuine_kernel_arc_of_maximal_line
    (fixedPairGale B Γ) (fixedPairGale B Δ) f g
    (fun t => (Γ+t • Δ).rank = Fintype.card H)
    (fun t ht => by rw [← fixedPairGale_line]; exact hmax t ht) hf hg
  obtain ⟨e,he,hlo⟩ := polynomial_arc_rank_at_least (affineLine Γ Δ)
  refine ⟨N,d,d*e,hd,by simp [hd,he],h0,h1,fun t ht => ?_⟩
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
  have hr := hlo t ht.2
  rw [atParam_line',atParam_line',zero_smul,add_zero,hΓ] at hr
  have hfull := (rank_le_card_height _).antisymm hr
  exact ⟨ht.1,hfull,by
    rw [fixedPairGale_line]
    exact hker t hfull ht.1⟩

#print axioms genuine_kernel_arc_of_maximal_line
#print axioms actual_fixed_pair_gale_arc
#print axioms fixedPairGale_row
end
end RectangularH3.Projective
