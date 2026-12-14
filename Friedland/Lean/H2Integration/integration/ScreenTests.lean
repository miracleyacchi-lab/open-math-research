import QuotientBlocks

/-! Project the repair into the actual cokernel before applying Hall--Rado.
A fixed linear map on the output need not be invertible. -/
namespace ResearchVerification.Friedland.RectH2.ActualGenericCompletion
open Matrix Module WeightedMoments PolynomialRightChart
  ActualSupportRank RegularRightChart MvPolynomial
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {G H W I K:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype W] [Fintype I] [DecidableEq I]
  [Fintype K]
variable (s:G→ℕ) (t:H→ℕ)
variable (L : I → Matrix W (Input s) ℂ) (lam : I → ℂ)
  (T : (W × Input t → ℂ) →ₗ[ℂ] (K → ℂ))

def screened (p:Param t→ℂ) := T.comp (jointRepair s t L lam p)

def screenMatrix : Matrix K (BasisIndex s t) (R t) := by
  classical
  exact (LinearMap.toMatrix (Pi.basisFun ℂ (W × Input t)) (Pi.basisFun ℂ K) T).map C *
    jointMatrix s t L lam

theorem eval_screenMatrix (p:Param t→ℂ) (hp:eval p (jointRegular t lam)≠0) :
    (screenMatrix s t L lam T).map (eval p) =
      eval p (∏ i, factorDen t lam i) •
        LinearMap.toMatrix (residualBasis s t) (Pi.basisFun ℂ K)
          (screened s t L lam T p) := by
  classical
  let P := LinearMap.toMatrix (Pi.basisFun ℂ (W × Input t)) (Pi.basisFun ℂ K) T
  have hP : (P.map (C : ℂ →+* R t)).map (eval p) = P := by ext; simp
  erw [screenMatrix,Matrix.map_mul,hP,eval_jointMatrix s t L lam p hp,
    Matrix.mul_smul,screened,LinearMap.toMatrix_comp _ (Pi.basisFun ℂ (W × Input t)) _]
def screenSupport (S:Finset (Nodes t)) :
    Matrix (K ⊕ (Nodes t × G)) (BasisIndex s t) (R t) :=
  FiniteDeformation.stack (screenMatrix s t L lam T) (supportMatrix s t S)
theorem screen_rank (p:Param t→ℂ) (hp:eval p (jointRegular t lam)≠0)
    (S:Finset (Nodes t)) :
    ((screenSupport s t L lam T S).map (eval p)).rank +
      finrank ℂ ↥(LinearMap.ker (screened s t L lam T p) ⊓
        SupportDimension.supported (canonicalColumns s t p) S)=
      finrank ℂ (Residual s t):= by
  classical
  obtain ⟨hr,ha⟩:= (joint_iff t lam p).mp hp
  have hn:= ((regular_iff t p).mp hr).1
  have hd:eval p (chartDet t)≠0:= by
    change eval p (chartDet t*nodeGood t)≠0 at hr
    rw [map_mul] at hr
    exact (mul_ne_zero_iff.mp hr).1
  have hdp:eval p (∏ i, factorDen t lam i) ≠ 0:= by
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [factorDen,map_mul]
    exact mul_ne_zero hd (eval_poleDen_ne_zero t p (lam i)
      ((regularPole_iff t p (lam i)).mp (ha i)).2)
  have hs:(screenSupport s t L lam T S).map (eval p)=
      FiniteDeformation.stack ((screenMatrix s t L lam T).map (eval p))
        ((supportMatrix s t S).map (eval p)):= by
    ext q j
    cases q <;> rfl
  rw [hs]
  exact SupportRankBridge.cleared_combined_rank
    (residualBasis s t) (screened s t L lam T p) (canonicalColumns s t p) S
    _ _ _ _ hdp hd (eval_screenMatrix s t L lam T p hp)
    (eval_supportMatrix s t p hn (canonicalInverse t p)
      (canonical_left_inverse t p hr) S)
omit [DecidableEq I] in
theorem screen_tests (U:R t) (hU:U≠0)
    (hpath:∀ g h,s g-t h≤3*t h+1)
    (hdim:∃ p:Param t→ℂ,eval p (jointRegular t lam)≠0 ∧
      finrank ℂ (LinearMap.ker (screened s t L lam T p))≤ Fintype.card (Nodes t)) :
    ∃ p:Param t→ℂ,eval p (jointRegular t lam)≠0 ∧ eval p U≠0 ∧
      ∃ ell:Nodes t→Module.Dual ℂ (G→ℂ),
        ∀ A:Residual s t,screened s t L lam T p A=0 →
          (∀ n,ell n (canonicalColumns s t p n A)=0)→A=0:= by
  classical
  obtain ⟨q,hq,hdet⟩:= joint_injective s t lam hpath
  obtain ⟨p,hp,hu,ell,hell⟩:= exists_repaired_scalar_tests
    (fun p => LinearMap.ker (screened s t L lam T p))
    (canonicalColumns s t) (screenSupport s t L lam T)
    (jointRegular t lam) (joint_nonzero t lam) U hU
    (fun p hp S => screen_rank s t L lam T p hp S)
    (by
      intro p hp σ
      obtain ⟨hr,ha⟩:= (joint_iff t lam p).mp hp
      refine ⟨permuteParams t p σ,(joint_iff t lam _).mpr
        ⟨regular_permute t p hr σ, fun i => regularPole_permute t p (lam i) (ha i) σ⟩,?_,?_⟩
      · unfold screened jointRepair
        simp only [actualPoleRepair_permute s t _ _ p hr σ]
      · exact canonical_columns_permute s t p hr σ)
    hdim ⟨q,hq,fun A _ => hdet A⟩
  exact ⟨p,hp,hu,ell,fun A hA => hell A (LinearMap.mem_ker.mpr hA)⟩
#print axioms screen_tests
end
end ResearchVerification.Friedland.RectH2.ActualGenericCompletion
