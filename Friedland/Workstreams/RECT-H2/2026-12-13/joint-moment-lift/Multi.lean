import RectPole

namespace ResearchVerification.Friedland.RectH2.ActualGenericCompletion

open Matrix Module WeightedMoments PolynomialRightChart
  ActualSupportRank RegularRightChart MvPolynomial

noncomputable section
variable {G H W I : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype W] [Fintype I] [DecidableEq I]
variable (s : G → ℕ) (t : H → ℕ)

/-- The parameters for every term of a repair are shared. -/
def jointRegular (lam : I → ℂ) : R t :=
  regularPoly t * ∏ i, regularPolePoly t (lam i)

omit [DecidableEq I] in
theorem joint_iff (lam : I → ℂ) (p : Param t → ℂ) :
    eval p (jointRegular t lam) ≠ 0 ↔
    eval p (regularPoly t) ≠ 0 ∧ ∀ i, eval p (regularPolePoly t (lam i)) ≠ 0 := by
  simp only [jointRegular,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    Finset.mem_univ,true_implies]

omit [DecidableEq I] in
theorem joint_nonzero (lam : I → ℂ) : jointRegular t lam ≠ 0 :=
  mul_ne_zero (regularPoly_nonzero t)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => regularPolePoly_nonzero t (lam i)))

variable (L : I → Matrix W (Input s) ℂ) (lam : I → ℂ)

def jointRepair (p : Param t → ℂ) : Residual s t →ₗ[ℂ] (W × Input t → ℂ) :=
  ∑ i, actualPoleRepair s t (L i) (lam i) p

def factorDen (i : I) : R t := chartDet t * poleDen t (lam i)

def jointMatrix : Matrix (W × Input t) (BasisIndex s t) (R t) :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, factorDen t lam j) •
    actualPoleRepairMatrix s t (L i) (lam i)

theorem eval_jointMatrix (p : Param t → ℂ) (hp : eval p (jointRegular t lam)≠0) :
    (jointMatrix s t L lam).map (eval p) =
      eval p (∏ i, factorDen t lam i) •
        LinearMap.toMatrix (residualBasis s t) (Pi.basisFun ℂ (W × Input t))
          (jointRepair s t L lam p) := by
  classical
  unfold jointMatrix jointRepair
  rw [map_sum,Finset.smul_sum]
  ext q k
  rw [Matrix.map_apply,Matrix.sum_apply,map_sum,Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have ev := congrArg (fun A : Matrix (W × Input t) (BasisIndex s t) ℂ => A q k)
    (eval_actualPoleRepairMatrix s t (L i) (lam i) p (((joint_iff t lam p).mp hp).2 i))
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul] at ev
  rw [Matrix.smul_apply,smul_eq_mul,map_mul,ev,Matrix.smul_apply,smul_eq_mul,← mul_assoc]
  have he := Finset.prod_erase_mul Finset.univ (factorDen t lam) hi
  rw [← he,map_mul]
  simp only [factorDen,map_mul]

def jointSupport (S : Finset (Nodes t)) :
    Matrix ((W × Input t) ⊕ (Nodes t × G)) (BasisIndex s t) (R t) :=
  FiniteDeformation.stack (jointMatrix s t L lam) (supportMatrix s t S)

theorem joint_rank (p : Param t → ℂ) (hp : eval p (jointRegular t lam)≠0)
    (S : Finset (Nodes t)) :
    ((jointSupport s t L lam S).map (eval p)).rank +
      finrank ℂ ↥(LinearMap.ker (jointRepair s t L lam p) ⊓
        SupportDimension.supported (canonicalColumns s t p) S)=
      finrank ℂ (Residual s t) := by
  classical
  obtain ⟨hr,ha⟩ := (joint_iff t lam p).mp hp
  have hn := ((regular_iff t p).mp hr).1
  have hd : eval p (chartDet t)≠0 := by
    change eval p (chartDet t*nodeGood t)≠0 at hr
    rw [map_mul] at hr
    exact (mul_ne_zero_iff.mp hr).1
  have hdp : eval p (∏ i, factorDen t lam i) ≠ 0 := by
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [factorDen,map_mul]
    exact mul_ne_zero hd (eval_poleDen_ne_zero t p (lam i)
      ((regularPole_iff t p (lam i)).mp (ha i)).2)
  have hs : (jointSupport s t L lam S).map (eval p)=
      FiniteDeformation.stack ((jointMatrix s t L lam).map (eval p))
        ((supportMatrix s t S).map (eval p)) := by
    ext q j
    cases q <;> rfl
  rw [hs]
  exact SupportRankBridge.cleared_combined_rank
    (residualBasis s t) (jointRepair s t L lam p) (canonicalColumns s t p) S
    _ _ _ _ hdp hd (eval_jointMatrix s t L lam p hp)
    (eval_supportMatrix s t p hn (canonicalInverse t p)
      (canonical_left_inverse t p hr) S)

omit [DecidableEq I] in
theorem joint_injective (hcap : ∀ g h,s g-t h≤3*t h+1) :
    ∃ p : Param t → ℂ,eval p (jointRegular t lam)≠0 ∧
      ∀ A : Residual s t,(∀ n,canonicalColumns s t p n A=0) → A=0 := by
  classical
  obtain ⟨q,hq,hdet⟩ := regular_injective_witness s t hcap
  have hqrank := canonical_support_rank s t q hq ∅
  rw [SupportDimension.supported_empty _ hdet,finrank_bot,add_zero] at hqrank
  obtain ⟨p,hp,hmax⟩ := GenericRankOpen.simultaneous_maximal_ranks
    (supportMatrix s t) (jointRegular t lam) (joint_nonzero t lam)
  have hprank := canonical_support_rank s t p ((joint_iff t lam p).mp hp).1 ∅
  have hbound := hmax (∅ : Finset (Nodes t)) q
  rw [hqrank] at hbound
  have hz : finrank ℂ (SupportDimension.supported (canonicalColumns s t p) ∅)=0 :=
    by omega
  have he := Submodule.finrank_eq_zero.mp hz
  refine ⟨p,hp,?_⟩
  intro A hA
  have hm : A ∈ SupportDimension.supported (canonicalColumns s t p) ∅ :=
    fun n _ => hA n
  rw [he] at hm
  simpa only [Submodule.mem_bot] using hm

/- Diagonal completion for the kernel of a sum of actual pole moments. -/
omit [DecidableEq I] in
theorem joint_tests
    (hpath : ∀ g h,s g-t h≤3*t h+1)
    (hdim : ∃ p : Param t → ℂ,eval p (jointRegular t lam)≠0 ∧
      finrank ℂ (LinearMap.ker (jointRepair s t L lam p))≤ Fintype.card (Nodes t)) :
    ∃ p : Param t → ℂ,eval p (jointRegular t lam)≠0 ∧
      ∃ ell : Nodes t → Module.Dual ℂ (G → ℂ),
        ∀ A : Residual s t,jointRepair s t L lam p A=0 →
          (∀ n,ell n (canonicalColumns s t p n A)=0) → A=0 := by
  classical
  obtain ⟨q,hq,hdet⟩ := joint_injective s t lam hpath
  obtain ⟨p,hp,ell,hell⟩ := exists_repaired_scalar_tests
    (fun p => LinearMap.ker (jointRepair s t L lam p))
    (canonicalColumns s t) (jointSupport s t L lam)
    (jointRegular t lam) (joint_nonzero t lam)
    (fun p hp S => joint_rank s t L lam p hp S)
    (by
      intro p hp σ
      obtain ⟨hr,ha⟩ := (joint_iff t lam p).mp hp
      refine ⟨permuteParams t p σ,(joint_iff t lam _).mpr
        ⟨regular_permute t p hr σ, fun i => regularPole_permute t p (lam i) (ha i) σ⟩,?_,?_⟩
      · unfold jointRepair
        simp only [actualPoleRepair_permute s t _ _ p hr σ]
      · exact canonical_columns_permute s t p hr σ)
    hdim ⟨q,hq,fun A _ => hdet A⟩
  exact ⟨p,hp,ell,fun A hA => hell A (LinearMap.mem_ker.mpr hA)⟩
end
end ResearchVerification.Friedland.RectH2.ActualGenericCompletion
