import SixOneEtaActualEntry
import SixOneClusterCommonLift141
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.FirstAxes.SixOne
open Matrix Polynomial
open scoped BigOperators Matrix
open SixOneEta
noncomputable section
variable {T R I J D : Type*} [Fintype T] [Fintype R] [Fintype I]
  [Fintype J] [DecidableEq J] [Fintype D]

/-- A single evaluation of the same ordinary bank, all projected B/C
columns, and the same W, in the fixed third-quotient coordinates Q. -/
def globalEtaMatrix
    (Q : Matrix T R ℂ) (O : Matrix R I ℂ) (Y dv : Matrix R J ℂ) (W : Matrix J D ℂ)
    (same : J → Bool) (dc du : J → ℂ) : Matrix T (I ⊕ D) (Polynomial ℂ) :=
  let d := fun j => den (same j) (dc j) (du j)
  let Cx := (C : ℂ →+* Polynomial ℂ)
  let P : Matrix R J (Polynomial ℂ) := Matrix.of fun i j =>
    C (Y i j) * clear d (fun k => num (same k) (dv i k)) j
  Q.map Cx * fromCols (guard d • O.map Cx) (P * W.map Cx)

omit [Fintype T] [Fintype I] [Fintype D] in
theorem globalEtaMatrix_eval
    (Q : Matrix T R ℂ) (O : Matrix R I ℂ) (Y dv : Matrix R J ℂ) (W : Matrix J D ℂ)
    (same : J → Bool) (dc du : J → ℂ) (η : ℂ)
    (hd : ∀ j, (den (same j) (dc j) (du j)).eval η ≠ 0) :
    (globalEtaMatrix Q O Y dv W same dc du).map (evalRingHom η) =
      (guard (fun j => den (same j) (dc j) (du j))).eval η •
      (Q * fromCols O ((Matrix.of fun i j => Y i j *
        ((num (same j) (dv i j)).eval η / (den (same j) (dc j) (du j)).eval η)) * W)) := by
  classical
  let d := fun j => den (same j) (dc j) (du j)
  let δ := (guard d).eval η
  let P : Matrix R J ℂ := fun i j => Y i j *
        ((num (same j) (dv i j)).eval η / (d j).eval η)
  have hO : ((guard d • O.map (C : ℂ →+* Polynomial ℂ))).map (evalRingHom η) = δ • O := by
    ext i j
    simp [δ]
  have hP :
      (Matrix.of (fun i j => C (Y i j) * clear d (fun k => num (same k) (dv i k)) j)).map
        (evalRingHom η) = δ • P := by
    ext i j
    change (C (Y i j) * clear d (fun k => num (same k) (dv i k)) j).eval η = δ * P i j
    rw [eval_mul, eval_C, clear_eval d _ η j (hd j)]
    change _ = (guard d).eval η * (Y i j *
      ((num (same j) (dv i j)).eval η / (d j).eval η))
    ring
  have hcols (L : Matrix R I ℂ) (M : Matrix R D ℂ) :
      fromCols (δ • L) (δ • M) = δ • fromCols L M := by
    ext i j
    cases j <;> rfl
  change ((Q.map (C : ℂ →+* Polynomial ℂ)) * fromCols
    (SixOneEta.guard d • O.map (C : ℂ →+* Polynomial ℂ))
    ((Matrix.of (fun i j => C (Y i j) * clear d (fun k => num (same k) (dv i k)) j)) *
      W.map (C : ℂ →+* Polynomial ℂ))).map (evalRingHom η) =
    δ • (Q * fromCols O (P * W))
  rw [Matrix.map_mul, Matrix.fromCols_map, Matrix.map_mul, hO]
  have hQ : (Q.map (C : ℂ →+* Polynomial ℂ)).map (evalRingHom η) = Q := by ext i j; simp
  have hW : (W.map (C : ℂ →+* Polynomial ℂ)).map (evalRingHom η) = W := by ext i j; simp
  rw [hQ, hW]
  change Q * fromCols (δ • O) (((Matrix.of _) : Matrix R J (Polynomial ℂ)).map _ * W) =
    δ • (Q * fromCols O (P * W))
  rw [hP, Matrix.smul_mul, hcols, Matrix.mul_smul]

/-- From the block-diagonal receiver limit, produce one η for the global
matrix, not separately chosen surjections for receiver projections. -/
theorem globalEta_receiver_surjective
    (Q : Matrix T R ℂ) (O : Matrix R I ℂ) (Y dv : Matrix R J ℂ) (W : Matrix J D ℂ)
    (same : J → Bool) (dc du : J → ℂ)
    (hc : ∀ j, same j = true → dc j = 0)
    (hd : ∀ j, (den (same j) (dc j) (du j)).eval 0 ≠ 0)
    (hzero : Function.Surjective
      (Q * fromCols O ((Matrix.of fun i j => Y i j *
        (if same j then dv i j / du j else 0)) * W)).mulVec) :
    ∃ η : ℂ, η ≠ 0 ∧ (∀ j, dc j + η * du j ≠ 0) ∧
      Function.Surjective
        (Q * fromCols O ((Matrix.of fun i j => Y i j *
          (η * dv i j / (dc j + η * du j))) * W)).mulVec := by
  classical
  let d := fun j => den (same j) (dc j) (du j)
  let M := globalEtaMatrix Q O Y dv W same dc du
  have h0 : Function.Surjective (M.map (evalRingHom 0)).mulVec := by
    rw [globalEtaMatrix_eval Q O Y dv W same dc du 0 hd]
    simp_rw [zero_slope_readback]
    intro t
    rcases hzero (fun i => ((guard d).eval 0)⁻¹ * t i) with ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [Matrix.smul_mulVec, hz]
    ext i
    change (SixOneEta.guard d).eval 0 * (((SixOneEta.guard d).eval 0)⁻¹ * t i) = t i
    rw [← mul_assoc, mul_inv_cancel₀ (guard_eval_ne d 0 hd), one_mul]
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨η,hη,hD,hM⟩ := common_cluster_lift (G := Unit) (fun _ => M)
    (fun _ => h0) (guard d) (guard_eval_ne d 0 hd)
  have hden : ∀ j, (d j).eval η ≠ 0 := by
    have hp : (∏ j, (d j).eval η) ≠ 0 := by
      simpa only [SixOneEta.guard, eval_prod] using hD
    exact fun j => Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ j)
  have hraw : ∀ j, dc j + η * du j ≠ 0 := by
    intro j
    cases h : same j with
    | false => simpa only [d, den, h, Bool.false_eq_true, if_false, eval_add, eval_mul, eval_C, eval_X] using hden j
    | true =>
        have hj : du j ≠ 0 := by simpa [d, den, h] using hden j
        simpa [hc j h] using mul_ne_zero hη hj
  have hM' := hM ()
  rw [globalEtaMatrix_eval Q O Y dv W same dc du η hden] at hM'
  have hrewrite (i : R) (j : J) := raw_slope_readback (same j) (dc j) (du j)
    (dv i j) η hη (hc j) (hden j)
  simp_rw [hrewrite] at hM'
  refine ⟨η,hη,hraw,?_⟩
  intro t
  obtain ⟨z,hz⟩ := hM' (fun i => (guard d).eval η * t i)
  refine ⟨z,?_⟩
  rw [Matrix.smul_mulVec] at hz
  ext i
  exact mul_left_cancel₀ hD (congrFun hz i)
end
end RectangularH3.FirstAxes.SixOne
