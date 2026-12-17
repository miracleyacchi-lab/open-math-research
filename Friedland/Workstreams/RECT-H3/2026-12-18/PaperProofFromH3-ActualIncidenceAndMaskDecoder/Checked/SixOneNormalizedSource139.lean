import SixOneMonomialMoment139
import SixOneAffineOpen139
import SixOneDivisibleBins138

/-! Produce one genuine completed-DD source on common knots, rather than
two independently chosen row families. This is the single receiver's
normalized algebra, before global tangent degeneration and gluing. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F] {K ell p : ℕ}

def coordMap (k : Fin K) (j : Fin ell) : Cols F K ell →ₗ[F] F :=
  (LinearMap.proj j : (Fin ell → F) →ₗ[F] F).comp
    (LinearMap.proj k : Cols F K ell →ₗ[F] (Fin ell → F))

def sourceEval (Y : Fin K → F) (z : Fin ell → F) : Cols F K ell →ₗ[F] F :=
  ∑ j,z j • (∑ k,Y k • coordMap k j)

theorem sourceEval_apply (Y : Fin K → F) (z : Fin ell → F) (x : Cols F K ell) :
    sourceEval Y z x = ∑ j,z j*(∑ k,Y k*x k j) := by
  simp [sourceEval,coordMap,LinearMap.sum_apply,smul_eq_mul]

def layoutY {w : ℕ} (J : Fin w → Fin K) (offset : ℕ) (x : F) (k : Fin K) : F :=
  monomialBin offset (fun s => if J s=k then 1 else 0) x

theorem layoutY_pair {w : ℕ} (J : Fin w → Fin K) (offset : ℕ) (t : F)
    (x : Cols F K ell) (j : Fin ell) :
    (∑ k,layoutY J offset t k*x k j)=monomialBin offset (fun s => x (J s) j) t := by
  classical
  simp_rw [layoutY,monomialBin,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [ite_mul,zero_mul,one_mul]
  rw [Finset.sum_ite_eq]
  simp [mul_comm]

def layoutPair {w₀ w₁ : ℕ} (J₀ : Fin w₀ → Fin K) (J₁ : Fin w₁ → Fin K)
    (t : Fin p → F) (z : Fin p → Fin ell → F) :
    Cols F K ell →ₗ[F] ((Fin p → F) × (Fin p → F)) :=
  (LinearMap.pi fun i => sourceEval (layoutY J₀ 0 (t i)) (z i)).prod
    (LinearMap.pi fun i => sourceEval (layoutY J₁ 0 (t i)) (z i))

def sourceY {w₀ w₁ : ℕ} (J₀ : Fin w₀ → Fin K) (J₁ : Fin w₁ → Fin K)
    (η : F) (t : Fin p → F) (i : Fin p) (k : Fin K) :=
  layoutY J₀ 0 (t i) k + η*layoutY J₁ w₀ (t i) k

def derivativeY (t w : Fin p → F) (power : ℕ) (Y : Fin p → Fin K → F)
    (i : Fin p) (k : Fin K) : F :=
  ∑ j,w j*completedPowerDD power (t j) (t i)*Y j k

def sourcePair (t w : Fin p → F) (power : ℕ) (Y : Fin p → Fin K → F)
    (z : Fin p → Fin ell → F) : Cols F K ell →ₗ[F] ((Fin p → F) × (Fin p → F)) :=
  (LinearMap.pi fun i => sourceEval (Y i) (z i)).prod
    (LinearMap.pi fun i => sourceEval (derivativeY t w power Y i) (z i))

theorem sourceEval_add_smul (Y Y' : Fin K → F) (η : F) (z : Fin ell → F)
    (x : Cols F K ell) :
    sourceEval (fun k => Y k+η*Y' k) z x = sourceEval Y z x + η*sourceEval Y' z x := by
  simp only [sourceEval_apply,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  simp_rw [mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [Infinite F]

/-- A single chosen Y and a single sum-zero weight vector w give both
ordinary and derivative slot tests, at one nonzero source perturbation. -/
theorem normalized_source_surj_of_layout
    {w₀ w₁ : ℕ} (h₀ : 0<w₀) (h₁ : 0<w₁) (ha : 0<w₀+w₁-1)
    (hp : w₀+2*w₁-2<p) (J₀ : Fin w₀ → Fin K) (J₁ : Fin w₁ → Fin K)
    (t : Fin p → F) (z : Fin p → Fin ell → F) (ht : Function.Injective t)
    (hL : Function.Surjective (layoutPair J₀ J₁ t z)) :
    ∃ (η : F) (w : Fin p → F), η≠0 ∧ (∑ i,w i)=0 ∧ w≠0 ∧
      Function.Surjective (sourcePair t w w₁ (sourceY J₀ J₁ η t) z) := by
  obtain ⟨w,hsum,hnz,hw⟩ := normalized_monomial_realization t ht h₀ h₁ ha hp
  let A := layoutPair J₀ J₁ t z
  let B : Cols F K ell →ₗ[F] ((Fin p → F) × (Fin p → F)) :=
    (LinearMap.pi fun i => sourceEval (layoutY J₁ w₀ (t i)) (z i)).prod 0
  obtain ⟨η,hη,hS⟩ := exists_nonzero_affine_surj A B hL
  have hd (i : Fin p) (k : Fin K) :
      derivativeY t w w₁ (sourceY J₀ J₁ η t) i k=η*layoutY J₁ 0 (t i) k :=
    hw (fun s => if J₀ s=k then 1 else 0) (fun s => if J₁ s=k then 1 else 0) η (t i)
  refine ⟨η,w,hη,hsum,hnz,fun y => ?_⟩
  obtain ⟨x,hx⟩ := hS (y.1,η⁻¹ • y.2)
  refine ⟨x,Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · have hi := congrFun (congrArg Prod.fst hx) i
    change sourceEval (fun k => layoutY J₀ 0 (t i) k + η*layoutY J₁ w₀ (t i) k)
      (z i) x=y.1 i
    rw [sourceEval_add_smul]
    exact hi
  · have hi := congrFun (congrArg Prod.snd hx) i
    change sourceEval (fun k => derivativeY t w w₁ (sourceY J₀ J₁ η t) i k) (z i) x=y.2 i
    simp_rw [hd]
    have h' := sourceEval_add_smul (0 : Fin K → F) (layoutY J₁ 0 (t i)) η (z i) x
    have h0 : sourceEval (0 : Fin K → F) (z i) x=0 := by simp [sourceEval_apply]
    simp only [Pi.zero_apply,zero_add,h0] at h'
    rw [h',show sourceEval (layoutY J₁ 0 (t i)) (z i) x=(η⁻¹ • y.2) i from by
      simpa [A,B,layoutPair] using hi]
    change η*(η⁻¹*y.2 i)=y.2 i
    rw [← mul_assoc,mul_inv_cancel₀ hη,one_mul]

#print axioms layoutY_pair
#print axioms normalized_source_surj_of_layout
end
end RectangularH3.FirstAxes.SixOne
