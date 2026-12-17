import SixOneCycleDet134
import SixOneCycleImage133
import SixOneBinDivisibility133
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Nonzero left-null row of the actual weighted-cycle evaluation; zero
entries are impossible by propagation around the same orbit. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix Polynomial
noncomputable section
variable {F : Type*} [Field F] {I : Type*} [Fintype I] [DecidableEq I]

def weightedCycle (σ : Equiv.Perm I) (a : I → F) : Matrix I I F :=
  (1 : Matrix I I F)+Matrix.of (fun i j => if σ j=i then a j else 0)

omit [Fintype I] in
theorem eval_binH_weighted (σ : Equiv.Perm I) (u : I → F) (e : I → ℕ) (x : F) :
    evalMatrix x (binH σ u e) = weightedCycle σ (fun i => u i*x^(e i)) := by
  ext i j
  change ((binH σ u e) i j).eval x = _
  simp only [binH_entry,weightedCycle,Matrix.add_apply,Matrix.one_apply,Matrix.of_apply,
    Polynomial.eval_add]
  split_ifs <;> simp

theorem weightedCycle_vecMul (σ : Equiv.Perm I) (a z : I → F) (j : I) :
    (z ᵥ* weightedCycle σ a) j = z j + z (σ j)*a j := by
  classical
  rw [weightedCycle, Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply]
  congr 1
  simp only [Matrix.vecMul,dotProduct,Matrix.of_apply,mul_ite,mul_zero]
  simp

theorem weightedCycle_mulVec (σ : Equiv.Perm I) (a y : I → F) (i : I) :
    (weightedCycle σ a).mulVec y i = y i + a (σ.symm i)*y (σ.symm i) := by
  classical
  rw [weightedCycle, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul]
  have he (j : I) : (σ j=i) = (j=σ.symm i) := propext ((σ.eq_symm_apply).symm)
  simp_rw [he]
  simp

/-- Every root of the actual one-cycle matrix with nonzero weights has
a single left row with no zero coordinate. No corank hypothesis enters. -/
theorem weightedCycle_left_nozero (σ : Equiv.Perm I) (ho : OrbitAll σ) (a : I → F)
    (ha : ∀ i, a i≠0) (hdet : (weightedCycle σ a).det=0) :
    ∃ z : I → F, (∀ j, z j≠0) ∧ z ᵥ* weightedCycle σ a = 0 := by
  obtain ⟨z,hzn,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hr (j : I) : z j + z (σ j)*a j=0 := by
    have hj := congrFun hz j
    simpa only [weightedCycle_vecMul,Pi.zero_apply] using hj
  refine ⟨z,fun j hj => hzn (funext fun i => ?_),hz⟩
  have hh (k : ℕ) : z ((σ^k) j)=0 := by
    induction k with
    | zero => simpa using hj
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      have h := hr ((σ^k) j)
      rw [ih, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right (ha _)
  obtain ⟨k,rfl⟩ := ho j i
  exact hh k

theorem evaluated_binH_left_nozero (σ : Equiv.Perm I) (ho : OrbitAll σ)
    (u : I → F) (e : I → ℕ) (hu : ∀ i, u i≠0) {x : F} (hx : x≠0)
    (hdet : (binH σ u e).det.eval x=0) :
    ∃ z : I → F, (∀ j, z j≠0) ∧ z ᵥ* evalMatrix x (binH σ u e) = 0 := by
  rw [eval_binH_weighted]
  apply weightedCycle_left_nozero σ ho _ (fun j => mul_ne_zero (hu j) (pow_ne_zero _ hx))
  rw [← eval_binH_weighted, ← eval_detMatrix]
  exact hdet

/-- In consecutive cycle coordinates the actual root test is exactly one
left-null equation. This is the corank-one image premise of polynomial division. -/
theorem evaluated_ordered_cycle_image {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (ho : OrbitAll σ)
    (hprev : ∀ j, σ.symm j=cyclicPrev j)
    (u : Fin (n+1) → F) (e : Fin (n+1) → ℕ) (hu : ∀ j, u j≠0)
    {x : F} (hx : x≠0) (hdet : (binH σ u e).det.eval x=0) :
    ∃ z : Fin (n+1) → F, (∀ j, z j≠0) ∧ ∀ y : Fin (n+1) → F,
      ((∑ j,z j*y j)=0 ↔ ∃ w, (evalMatrix x (binH σ u e)).mulVec w = y) := by
  obtain ⟨z,hz,hl⟩ := evaluated_binH_left_nozero σ ho u e hu hx hdet
  let B := evalMatrix x (binH σ u e)
  let a (j : Fin (n+1)) := u j*x^(e j)
  have hm (w : Fin (n+1) → F) : B.mulVec w = cycleColumnMap a w := by
    funext j
    simp [B,eval_binH_weighted,weightedCycle_mulVec,cycleColumnMap,hprev,a]
  have hleft (w : Fin (n+1) → F) : (∑ j,z j*cycleColumnMap a w j)=0 := by
    have hh : z ⬝ᵥ (B *ᵥ w)=0 := by
      rw [dotProduct_mulVec, show z ᵥ* B = 0 from hl, zero_dotProduct]
    rw [hm] at hh
    exact hh
  refine ⟨z,hz,fun y => ?_⟩
  change ((∑ j,z j*y j)=0 ↔ ∃ w, B.mulVec w=y)
  simp_rw [hm]
  exact cycleColumnMap_image a z (hz 0) hleft y

#print axioms evaluated_binH_left_nozero
#print axioms evaluated_ordered_cycle_image
end
end RectangularH3.FirstAxes.SixOne
