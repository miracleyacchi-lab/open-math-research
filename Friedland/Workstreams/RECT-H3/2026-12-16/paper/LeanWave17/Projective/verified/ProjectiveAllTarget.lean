import ProjectiveCleared
import Mathlib.Data.Matrix.Block

/-! Join compatible output tests on one polynomial chart. All targets
use the same G, chart denominator and recorded section. Cross-output
vanishing is visible in the statement; it is not inferred from local
surjectivity. -/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K σ I C T : Type*} [Field K] [Infinite K] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [Fintype T] {D U : C → Type*}
  [∀ j,Fintype (D j)] [∀ j,Fintype (U j)]

theorem block_mulVec {R : Type*} [Semiring R] {M N : C → Type*}
    [∀ j,Fintype (N j)] (A : ∀ j,Matrix (M j) (N j) R)
    (s : (Σ j,N j)→R) (j : C) (d : M j) :
    (blockDiagonal' A *ᵥ s) ⟨j,d⟩ = (A j *ᵥ fun u => s ⟨j,u⟩) d := by
  rw [Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum,Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hi)]
  · simp

theorem block_surj {R : Type*} [Semiring R] {M N : C → Type*}
    [∀ j,Fintype (N j)] (A : ∀ j,Matrix (M j) (N j) R)
    (hs : ∀ j,Function.Surjective (A j).mulVec) :
    Function.Surjective (blockDiagonal' A).mulVec := by
  intro y
  choose x hx using fun j => hs j (fun d => y ⟨j,d⟩)
  exact ⟨fun p => x p.1 p.2,funext fun ⟨j,d⟩ => (block_mulVec A _ j d).trans (congrFun (hx j) d)⟩

abbrev Outputs (D : C→Type*) := Σ j,D j
abbrev RecordIndex (D : C→Type*) (T : Type*) := Σ j,D j×T

def recordIndex (D : C→Type*) (T : Type*) : RecordIndex D T ≃ Outputs D × T where
  toFun p := (⟨p.1,p.2.1⟩,p.2.2)
  invFun p := ⟨p.1.1,p.1.2,p.2⟩
  left_inv := by rintro ⟨j,d,t⟩; rfl
  right_inv := by rintro ⟨⟨j,d⟩,t⟩; rfl

def localRows {R : Type*} (M : Matrix (Outputs D×T) (Outputs U) R) (j : C) :
    Matrix (D j×T) (U j) R :=
  of fun t u => M (⟨j,t.1⟩,t.2) ⟨j,u⟩

def Exclusive {R : Type*} [Zero R] (M : Matrix (Outputs D×T) (Outputs U) R) : Prop :=
  ∀ j l, j≠l → ∀ d t u, M (⟨j,d⟩,t) ⟨l,u⟩=0

theorem all_of_local {R : Type*} [Semiring R] (M : Matrix (Outputs D×T) (Outputs U) R)
    (he : Exclusive M) (hs : ∀ j,Function.Surjective (localRows M j).mulVec) :
    Function.Surjective M.mulVec := by
  have H : M.submatrix (recordIndex D T) id = blockDiagonal' (localRows M) := by
    ext ⟨j,d,t⟩ ⟨l,u⟩
    by_cases h : j=l
    · subst l
      simp [localRows,recordIndex]
    · exact (he j l h d t u).trans (blockDiagonal'_apply_ne _ _ _ h).symm
  intro y
  obtain ⟨s,hs⟩ := block_surj (localRows M) hs (fun p => y (recordIndex D T p))
  refine ⟨s,funext fun ⟨⟨j,d⟩,t⟩ => ?_⟩
  have h := congrFun hs (⟨j,d,t⟩ : RecordIndex D T)
  rwa [← H] at h

theorem surj_smul_iff {P V : Type*} [Fintype V]
    (A : Matrix P V K) (s : K) (hs : s≠0) :
    Function.Surjective (s • A).mulVec ↔ Function.Surjective A.mulVec := by
  constructor
  · intro h y
    obtain ⟨v,hv⟩ := h (s • y)
    exact ⟨v,smul_right_injective _ hs ((Matrix.smul_mulVec _ _ _).symm.trans hv)⟩
  · intro h y
    obtain ⟨v,hv⟩ := h (s⁻¹ • y)
    exact ⟨v,by rw [Matrix.smul_mulVec,hv,smul_inv_smul₀ hs]⟩

/-- Per-output witnesses may differ. They must all live in the same
shared polynomial parameterization p, and the blocks must be exclusive
on its one valid parameter chart. -/
theorem common_differential
    (p : ChartDirections (MvPolynomial σ K) I (Outputs D) T (Outputs U))
    (valid : Contact.Generic (fun x : σ→K =>
      (p.map (eval x)).basis.det≠0 ∧ Exclusive (clearedMatrix (p.map (eval x)))))
    (hw : ∀ j : C, ∃ x : σ→K, ∃ J : Matrix I I K,
      (p.map (eval x)).basis*J=1 ∧
      Function.Surjective (localRows (actualMatrix (p.map (eval x)) J) j).mulVec) :
    Contact.Generic (fun x : σ→K => ∃ J : Matrix I I K,
      (p.map (eval x)).basis*J=1 ∧
      Function.Surjective (actualMatrix (p.map (eval x)) J).mulVec) := by
  classical
  have hg (j : C) : Contact.Generic (fun x : σ→K =>
      Function.Surjective (localRows (clearedMatrix (p.map (eval x))) j).mulVec) := by
    have hmap (x : σ→K) :
        (localRows (clearedMatrix p) j).map (eval x) =
        localRows (clearedMatrix (p.map (eval x))) j := by
      ext i u
      exact congrFun (congrFun (cleared_matrix_map p (eval x)) (⟨j,i.1⟩,i.2)) ⟨j,u⟩
    have hf : ∃ x : σ→K,
        Function.Surjective ((localRows (clearedMatrix p) j).map (eval x)).mulVec := by
      obtain ⟨x,J,hJ,hx⟩ := hw j
      have hdet := Matrix.det_ne_zero_of_right_inverse hJ
      refine ⟨x,?_⟩
      rw [hmap,cleared_matrix _ J hJ]
      exact (surj_smul_iff _ _ (pow_ne_zero 2 hdet)).mpr hx
    exact (Contact.generic_surjective _ hf).mono (fun x h => hmap x ▸ h)
  apply (valid.and (Contact.generic_forall hg)).mono
  rintro x ⟨⟨hd,he⟩,hs⟩
  have hi := Matrix.mul_nonsing_inv (p.map (eval x)).basis (isUnit_iff_ne_zero.mpr hd)
  refine ⟨_,hi,?_⟩
  apply (surj_smul_iff _ _ (pow_ne_zero 2 hd)).mp
  rw [← cleared_matrix _ _ hi]
  exact all_of_local _ he hs

#print axioms block_surj
#print axioms common_differential
end
end RectangularH3.Projective
