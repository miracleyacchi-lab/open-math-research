import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! A single polynomial right-kernel vector for each actual omitted-label
full pivot. This is a chart-free formula in the entries of that pivot. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F] {n : ℕ}

def prependPivot (x : Fin (n+1) → R) (A : Matrix (Fin n) (Fin (n+1)) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Fin.cons x A

def pivotCofactor (A : Matrix (Fin n) (Fin (n+1)) R) (j : Fin (n+1)) : R :=
  (-1)^j.val * (A.submatrix id j.succAbove).det

theorem prependPivot_det (x : Fin (n+1) → R) (A : Matrix (Fin n) (Fin (n+1)) R) :
    (prependPivot x A).det=x ⬝ᵥ pivotCofactor A := by
  rw [Matrix.det_succ_row_zero]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  have h : (prependPivot x A).submatrix Fin.succ j.succAbove =
      A.submatrix id j.succAbove := by ext; rfl
  rw [h]
  change (-1)^j.val*x j*(A.submatrix id j.succAbove).det =
    x j*((-1)^j.val*(A.submatrix id j.succAbove).det)
  ring

theorem pivotCofactor_in_ker (A : Matrix (Fin n) (Fin (n+1)) R) :
    A.mulVec (pivotCofactor A)=0 := by
  funext i
  change A i ⬝ᵥ pivotCofactor A=0
  rw [← prependPivot_det]
  apply Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
  rfl

theorem pivotCofactor_map (A : Matrix (Fin n) (Fin (n+1)) R) (φ : R →+* S) :
    pivotCofactor (A.map φ)=φ ∘ pivotCofactor A := by
  funext j
  change (-1: S)^j.val * ((A.map φ).submatrix id j.succAbove).det=
    φ ((-1)^j.val * (A.submatrix id j.succAbove).det)
  rw [map_mul,map_pow,map_neg,map_one,RingHom.map_det,RingHom.mapMatrix_apply]
  rfl

theorem prependPivot_full (A : Matrix (Fin n) (Fin (n+1)) F)
    (hA : LinearIndependent F (fun i => A i)) :
    ∃ x, (prependPivot x A).det≠0 := by
  obtain ⟨x,hx⟩ := exists_linearIndependent_cons_of_lt_finrank hA
    (by simp)
  refine ⟨x,?_⟩
  have hv : IsUnit (prependPivot x A) := Matrix.vecMul_injective_iff_isUnit.mp
    (Matrix.vecMul_injective_iff.mpr hx)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hv).ne_zero

theorem pivotCofactor_spans (A : Matrix (Fin n) (Fin (n+1)) F)
    (hA : LinearIndependent F (fun i => A i)) :
    pivotCofactor A≠0 ∧
      ∀ v, A.mulVec v=0 ↔ ∃ c : F,v=c • pivotCofactor A := by
  obtain ⟨x,hx⟩ := prependPivot_full A hA
  have hb : Function.Injective (prependPivot x A).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hx.isUnit)
  rw [prependPivot_det] at hx
  constructor
  · intro hc
    rw [hc,dotProduct_zero] at hx
    exact hx rfl
  · intro v
    constructor
    · intro hv
      let c := (x ⬝ᵥ v)/(x ⬝ᵥ pivotCofactor A)
      have hc : c*(x ⬝ᵥ pivotCofactor A)=x ⬝ᵥ v := div_mul_cancel₀ _ hx
      refine ⟨c,hb (funext fun i => ?_)⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · change x ⬝ᵥ v=x ⬝ᵥ (c • pivotCofactor A)
        rw [dotProduct_smul,smul_eq_mul,hc]
      · change A j ⬝ᵥ v=A j ⬝ᵥ (c • pivotCofactor A)
        have h₀ : A j ⬝ᵥ v=0 := congrFun hv j
        have h₁ : A j ⬝ᵥ pivotCofactor A=0 := congrFun (pivotCofactor_in_ker A) j
        rw [dotProduct_smul,h₀,h₁,smul_zero]
    · rintro ⟨c,rfl⟩
      rw [Matrix.mulVec_smul,pivotCofactor_in_ker,smul_zero]

#print axioms pivotCofactor_in_ker
#print axioms pivotCofactor_map
#print axioms pivotCofactor_spans
end
end RectangularH3.FirstAxes.SixOne
