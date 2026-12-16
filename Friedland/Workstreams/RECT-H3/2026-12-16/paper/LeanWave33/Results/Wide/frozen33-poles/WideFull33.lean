import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.Tuple.Basic

/-! Full spark tables in prescribed coordinates. No generic choice or
independence of unverified subspaces is used. -/
namespace RectangularH3.Wide29.Poles
open scoped BigOperators
noncomputable section

variable {I : Type} {k : ℕ}

def frame (V : I → Fin k → ℂ) (e : Fin k ↪ I) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => V (e i) j

def Full (V : I → Fin k → ℂ) : Prop := ∀ e : Fin k ↪ I, IsUnit (frame V e)
def Standard (V : I → Fin k → ℂ) (e : Fin k ↪ I) : Prop :=
  ∀ i j, V (e i) j=if i=j then 1 else 0

theorem normalized [Fintype I] (e : Fin k ↪ I) :
    ∃ V : I → Fin k → ℂ, Full V ∧ Standard V e := by
  let u : I → ℂ := fun i => ((Fintype.equivFin I i).val:ℂ)
  have hu : Function.Injective u := by
    intro i j h
    apply (Fintype.equivFin I).injective
    apply Fin.ext
    unfold u at h
    exact_mod_cast h
  let U : I → Fin k → ℂ := fun i j => u i ^ j.val
  have hf : Full U := by
    intro E
    change IsUnit (Matrix.vandermonde (u ∘ E))
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr (hu.comp E.injective)))
  let A := frame U e
  let V : I → Fin k → ℂ := fun i j => ∑ l, U i l*A⁻¹ l j
  have he : ∀ E : Fin k ↪ I, frame V E = frame U E * A⁻¹ := by
    intro E
    ext i j
    rw [Matrix.mul_apply]; rfl
  refine ⟨V,?_,?_⟩
  · intro E
    rw [he]
    exact (hf E).mul (Matrix.isUnit_nonsing_inv_iff.mpr (hf e))
  · intro i j
    have h : frame V e = 1 := (he e).trans
      (Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp (hf e)))
    change frame V e i j=_
    rw [h,Matrix.one_apply]

theorem Full.detect {V : I → Fin k → ℂ} (hf : Full V)
    (e : Fin k ↪ I) (x : Fin k → ℂ) (hh : ∀ j, ∑ i, x i*V (e i) j=0) :
    x=0 := by
  apply Matrix.vecMul_injective_of_isUnit (hf e)
  simp only [Matrix.zero_vecMul]
  exact funext hh

theorem Full.kill {V : I → Fin k → ℂ} (hf : Full V)
    (e : Fin k ↪ I) (x : Fin k → ℂ) (hh : ∀ i, ∑ j,V (e i) j*x j=0) :
    x=0 := by
  apply Matrix.mulVec_injective_of_isUnit (hf e)
  rw [Matrix.mulVec_zero]
  exact funext hh

theorem outside {V : I → Fin k → ℂ} {e : Fin k ↪ I} (hf : Full V) (hs : Standard V e)
    {u : I} (hu : ∀ i, e i≠u) (j : Fin k) : V u j ≠ 0 := by
  let E : Fin k ↪ I := ⟨fun i => if i=j then u else e i, by
    intro i l
    by_cases hi : i=j <;> by_cases hl : l=j <;>
      simp [hi,hl,hu,fun s => (hu s).symm]⟩
  intro h
  let x : Fin k → ℂ := fun s => if s=j then 1 else 0
  have hz : x=0 := hf.kill E x (by
    intro i
    have h₀ : V (E i) j=0 := by
      change V (if i=j then u else e i) j=0
      by_cases hi : i=j
      · simpa [hi] using h
      · simpa [hi] using (hs i j).trans (if_neg hi)
    simp [x,mul_ite,h₀])
  have := congrFun hz j
  simp [x] at this

def extend (u : I) (e : Fin k ↪ I) (hu : ∀ j,e j≠u) : Fin (k+1) ↪ I :=
  ⟨Fin.cons u e,by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hu,fun s => (hu s).symm]⟩

@[simp] theorem extend_zero (u : I) (e : Fin k ↪ I) (hu : ∀ j,e j≠u) :
    extend u e hu 0 = u := by
  change Fin.cons (α:=fun _ : Fin (k+1) => I) u e 0 = u
  simp

@[simp] theorem extend_succ (u : I) (e : Fin k ↪ I) (hu : ∀ j,e j≠u) (i : Fin k) :
    extend u e hu i.succ = e i := by
  change Fin.cons (α:=fun _ : Fin (k+1) => I) u e i.succ = e i
  simp

/-- Prescribe zero on exactly k hidden nodes; all other evaluations are
nonzero by injectivity of the k+1-row systems. -/
theorem Full.separator {V : I → Fin (k+1) → ℂ} (hf : Full V)
    (e : Fin k ↪ I) (u : I) (hu : ∀ i,e i≠u) :
    ∃ x : Fin (k+1) → ℂ,
      (∀ i, ∑ r, V (e i) r*x r=0) ∧
      (∀ t, (∀ i,e i≠t) → ∑ r, V t r*x r≠0) := by
  let E := extend u e hu
  obtain ⟨x,hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr (hf E))
    (fun r => if r=0 then 1 else 0)
  have h₁ : ∑ r, V u r*x r=1 := by
    have h := congrFun hx 0
    simpa [E,Matrix.mulVec,dotProduct,frame] using h
  have h₀ (i : Fin k) : ∑ r,V (e i) r*x r=0 := by
    have h := congrFun hx i.succ
    simpa [E,Matrix.mulVec,dotProduct,frame] using h
  refine ⟨x,h₀,?_⟩
  intro t ht he
  have hz : x=0 := hf.kill (extend t e ht) x (by
    intro i
    cases i using Fin.cases with
    | zero => simpa using he
    | succ j => simpa using h₀ j)
  simp [hz] at h₁

#print axioms normalized
#print axioms outside
#print axioms Full.separator
end
end RectangularH3.Wide29.Poles
