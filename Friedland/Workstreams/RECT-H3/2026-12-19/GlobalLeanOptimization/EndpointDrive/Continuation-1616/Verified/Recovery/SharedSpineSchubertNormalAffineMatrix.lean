import SharedSpineSchubertScalarReserveFixedChart
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.SharedSpine
open Module LinearMap Matrix
abbrev ReserveY (b₀ k : ℕ) := Fin b₀ ⊕ Fin k

/-- Fixed-coordinate polynomial map for the normal-frame incidence: the unrestricted
dual Y change multiplies the core+scalar columns and leaves D unchanged.
The padded d-frame yields the f-frame by the coordinate inclusion. -/
noncomputable def fullNormalAffineFrame
    {K D B : Type} [CommRing K] (b₀ k f d : ℕ) (hfd : f ≤ d) (batch : Fin k → B)
    [DecidableEq B] (N : Matrix (ReserveY b₀ k) (ReserveY b₀ k) K)
    (H : Fin k → Matrix (Fin b₀ ⊕ D) (Fin d) K)
    (L : Fin k → Matrix (Fin k) (Fin f) K) :
    Fin k → Matrix (ReserveY b₀ k ⊕ D) (Fin f) K :=
  fun i y l => y.elim (fun j =>
    (N *ᵥ (fun z : ReserveY b₀ k => z.elim (fun a => H i (Sum.inl a) (Fin.castLE hfd l))
      (fun a => if batch i = batch a then 0 else L i a l))) j)
    (fun z => H i (Sum.inr z) (Fin.castLE hfd l))

theorem fullNormalAffineFrame_surjective
    {K D B : Type} [Field K] [Fintype D] [DecidableEq D]
    (b₀ k f d : ℕ) (hfd : f ≤ d) (batch : Fin k → B) [DecidableEq B]
    (h : ∀ j, k + Fintype.card {i : Fin k // batch i = batch j} * f ≤ b₀ + k)
    (target : Fin k → Matrix (ReserveY b₀ k ⊕ D) (Fin f) K) :
    ∃ N H L, fullNormalAffineFrame b₀ k f d hfd batch N H L = target := by
  classical
  let Y := ReserveY b₀ k
  let A : Fin k → Fin f → Dual K ((Y → K) × (D → K)) := fun i l =>
    (∑ y : Y, target i (Sum.inl y) l • (proj y : (Y → K) →ₗ[K] K)).coprod
      (∑ d : D, target i (Sum.inr d) l • (proj d : (D → K) →ₗ[K] K))
  have hdim : finrank K (Y → K) = b₀ + k := by simp [Y,ReserveY]
  have hA₁ (i : Fin k) (l : Fin f) (j : Y) :
      A i l (Pi.single j 1,0) = target i (Sum.inl j) l := by
    simp only [A,coprod_apply,map_zero,add_zero,LinearMap.sum_apply,LinearMap.smul_apply,proj_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
      (fun hi => (hi (Finset.mem_univ _)).elim)]
    simp
  have hA₂ (i : Fin k) (l : Fin f) (j : D) :
      A i l (0,Pi.single j 1) = target i (Sum.inr j) l := by
    simp only [A,coprod_apply,map_zero,zero_add,LinearMap.sum_apply,LinearMap.smul_apply,proj_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
      (fun hi => (hi (Finset.mem_univ _)).elim)]
    simp
  obtain ⟨M,H,lift,hOwn,hA⟩ := prescribed_full_normal_fixed_affine_chart
    b₀ k f d hdim hfd batch A (by simpa [hdim] using h)
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin b₀) (Fin k) K K
  let M₀ : (Y → K) ≃ₗ[K] (Y → K) := e.trans M
  let N : Matrix Y Y K := fun i j => M₀.symm (Pi.single i 1) j
  let Z : Fin k → Matrix (Fin b₀ ⊕ D) (Fin d) K := fun i j l =>
    j.elim (fun x => H i l (Pi.single x 1,0)) (fun x => H i l (0,Pi.single x 1))
  refine ⟨N,Z,fun i j l => lift i l j,?_⟩
  funext i
  ext j l
  cases j with
  | inl j =>
    let w := M₀.symm (Pi.single j 1)
    have hw : M ((fun t => w (Sum.inl t)),(fun a => w (Sum.inr a))) = Pi.single j 1 :=
      M₀.apply_symm_apply _
    rw [← hA₁ i l j, ← hw, hA i l]
    change (∑ z : Y, w z * (z.elim
      (fun a => H i (Fin.castLE hfd l) (Pi.single a 1,0))
      (fun a => if batch i = batch a then 0 else lift i l a))) = _
    rw [Fintype.sum_sum_type]
    congr 1
    · let t := (H i (Fin.castLE hfd l)).comp (inl K (Fin b₀ → K) (D → K))
      change ∑ z, w (Sum.inl z) * t (Pi.single z 1) = t (fun z => w (Sum.inl z))
      have hw' := (Pi.basisFun K (Fin b₀)).sum_repr (fun z => w (Sum.inl z))
      simp only [Pi.basisFun_apply,Pi.basisFun_repr] at hw'
      rw [← hw',map_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [map_smul]
      rfl
    · apply Finset.sum_congr rfl
      intro z _
      by_cases hz : batch i = batch z <;> simp [hz,hOwn i z]
  | inr j =>
    have hw : M (0,0) = 0 := map_zero M
    rw [← hA₂ i l j, ← hw,hA i l]
    simp [fullNormalAffineFrame,Z]
#print axioms fullNormalAffineFrame_surjective
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial
abbrev NormalFrameAffineVars (b₀ k f d : ℕ) (D : Type) :=
  (ReserveY b₀ k × ReserveY b₀ k) ⊕
    ((Fin k × (Fin b₀ ⊕ D) × Fin d) ⊕ (Fin k × Fin k × Fin f))
/-- Literal polynomial normal-frame chart in the dual coordinate change,
the core extended frames, and the free scalar tails. -/
noncomputable def fullNormalAffinePolynomial
    {K D B : Type} [CommRing K] [DecidableEq B]
    (b₀ k f d : ℕ) (hfd : f ≤ d) (batch : Fin k → B) :
    Fin k → Matrix (ReserveY b₀ k ⊕ D) (Fin f)
      (MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) :=
  fullNormalAffineFrame b₀ k f d hfd batch
    (fun i j => X (Sum.inl (i,j)))
    (fun i j l => X (Sum.inr (Sum.inl (i,j,l))))
    (fun i j l => X (Sum.inr (Sum.inr (i,j,l))))

theorem full_normal_Q_pullback_nonzero
    {K D B : Type} [Field K] [Infinite K] [Fintype D] [DecidableEq D] [DecidableEq B]
    (b₀ k f d : ℕ) (hfd : f ≤ d) (batch : Fin k → B)
    (h : ∀ j, k + Fintype.card {i : Fin k // batch i = batch j} * f ≤ b₀ + k)
    (Q : MvPolynomial (Fin k × (ReserveY b₀ k ⊕ D) × Fin f) K) (hQ : Q ≠ 0) :
    aeval (fun t => fullNormalAffinePolynomial (K := K) (D := D) b₀ k f d hfd batch t.1 t.2.1 t.2.2) Q ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, eval x Q ≠ 0 := by
    by_contra! hn
    exact hQ (MvPolynomial.funext fun x => (hn x).trans (map_zero _).symm)
  let target : Fin k → Matrix (ReserveY b₀ k ⊕ D) (Fin f) K := fun i j l => x (i,j,l)
  obtain ⟨N,H,L,he⟩ := fullNormalAffineFrame_surjective b₀ k f d hfd batch h target
  let v : NormalFrameAffineVars b₀ k f d D → K :=
    Sum.elim (fun t => N t.1 t.2)
      (Sum.elim (fun t => H t.1 t.2.1 t.2.2) (fun t => L t.1 t.2.1 t.2.2))
  have hEval : ∀ i j l, eval v (fullNormalAffinePolynomial (K := K) (D := D) b₀ k f d hfd batch i j l) =
      fullNormalAffineFrame b₀ k f d hfd batch N H L i j l := by
    intro i j l
    cases j with
    | inl j =>
      simp only [fullNormalAffinePolynomial,fullNormalAffineFrame,Sum.elim_inl,mulVec,dotProduct,map_sum,map_mul,eval_X,v]
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      cases y with
      | inl y => simp
      | inr y => by_cases hy : batch i = batch y <;> simp [hy]
    | inr j => simp [fullNormalAffinePolynomial,fullNormalAffineFrame,v]
  intro hz
  have hz' := congrArg (aeval v) hz
  rw [comp_aeval_apply,map_zero] at hz'
  have hv : (fun t : Fin k × (ReserveY b₀ k ⊕ D) × Fin f =>
      aeval v (fullNormalAffinePolynomial (K := K) (D := D) b₀ k f d hfd batch t.1 t.2.1 t.2.2)) = x := by
    funext ⟨i,j,l⟩
    rw [aeval_eq_eval,hEval,he]
  rw [hv] at hz'
  exact hx hz'
#print axioms full_normal_Q_pullback_nonzero
end RectangularH3.SharedSpine
