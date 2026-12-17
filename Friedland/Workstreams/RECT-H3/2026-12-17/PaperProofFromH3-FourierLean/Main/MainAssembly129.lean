import MainConic129
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Add the disjoint two-spaces for ordinary labels to the actual conic column map. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
noncomputable section

variable {O : Type*} {Tail : Type*} [AddCommGroup Tail] [Module ℂ Tail]

abbrev MainSpace (O Tail : Type*) := (Fin 5 → ℂ) × (O → Fin 2 → ℂ) × Tail
abbrev Target (O : Type*) := (ℂ × ℂ) × (O → ℂ)

def ordinaryMark (p : ℂ) : Fin 2 → ℂ := ![1, p]

def ordinaryEval (μ : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun x := x 1 - μ * x 0
  map_add' x y := by
    simp only [Pi.add_apply]
    ring
  map_smul' d x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

theorem ordinary_eval_mark (μ p : ℂ) : ordinaryEval μ (ordinaryMark p) = p - μ := by
  simp [ordinaryEval, ordinaryMark]

theorem ordinary_eval_owner (μ : ℂ) : ordinaryEval μ (ordinaryMark μ) = 0 := by
  rw [ordinary_eval_mark, sub_self]

theorem ordinary_eval_nonowner {μ p : ℂ} (hp : p ≠ μ) :
    ordinaryEval μ (ordinaryMark p) ≠ 0 := by
  rw [ordinary_eval_mark]
  exact sub_ne_zero.mpr hp

def manyOrdinary (μ : O → ℂ) : (O → Fin 2 → ℂ) →ₗ[ℂ] O → ℂ :=
  LinearMap.pi (fun k => (ordinaryEval (μ k)).comp (LinearMap.proj k))

/-- Each conic output depends only on the common five-space; each ordinary
    output depends only on its own two-space; unused first dimensions vanish. -/
def assembledColumn (lam η u : ℂ) (μ : O → ℂ) :
    MainSpace O Tail →ₗ[ℂ] Target O :=
  ((columnMap lam η u).comp (LinearMap.fst ℂ _ _)).prod
    ((manyOrdinary μ).comp ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)))

theorem assembledColumn_apply (lam η u : ℂ) (μ : O → ℂ) (x : MainSpace O Tail) :
    assembledColumn lam η u μ x =
      (columnMap lam η u x.1, fun k => ordinaryEval (μ k) (x.2.1 k)) := rfl

theorem assembledColumn_surjective (lam η u : ℂ) (μ : O → ℂ)
    (hlam : lam ≠ 0) (hu : u ≠ 0) :
    Function.Surjective (assembledColumn lam η u μ : MainSpace O Tail → Target O) := by
  intro y
  obtain ⟨x, hx⟩ := columnMap_surjective (η := η) hlam hu y.1
  refine ⟨(x, (fun k => ![0, y.2 k]), 0), ?_⟩
  rw [assembledColumn_apply, hx, Prod.ext_iff]
  refine ⟨rfl, ?_⟩
  funext k
  simp [ordinaryEval]

def mainB (t : ℂ) : MainSpace O Tail := (conicB t, 0, 0)
def mainA (t : ℂ) : MainSpace O Tail := (conicA t, 0, 0)
def embedOrdinary [DecidableEq O] (k : O) (p : ℂ) : MainSpace O Tail :=
  (0, fun l => if l = k then ordinaryMark p else 0, 0)

theorem assembled_owners [DecidableEq O] (lam η u : ℂ) (μ : O → ℂ) (hη : η ≠ 1) :
    mainB (O := O) (Tail := Tail) lam ∈ LinearMap.ker (assembledColumn lam η u μ) ∧
    mainA (O := O) (Tail := Tail) η ∈ LinearMap.ker (assembledColumn lam η u μ) ∧
    (∀ k, embedOrdinary (Tail := Tail) k (μ k) ∈
      LinearMap.ker (assembledColumn lam η u μ)) := by
  obtain ⟨hb, ha⟩ := owners_in_kernel lam η u hη
  change columnMap lam η u (conicB lam) = 0 at hb
  change columnMap lam η u (conicA η) = 0 at ha
  refine ⟨?_, ?_, ?_⟩
  · simp [LinearMap.mem_ker, assembledColumn_apply, mainB, hb]
    rfl
  · simp [LinearMap.mem_ker, assembledColumn_apply, mainA, ha]
    rfl
  · intro k
    rw [LinearMap.mem_ker, assembledColumn_apply, Prod.ext_iff]
    simp only [embedOrdinary, map_zero, Prod.fst_zero, Prod.snd_zero, true_and]
    funext l
    by_cases h : l = k
    · subst l
      simp [ordinary_eval_owner]
    · simp [h]

/-- The full prospective list of conic and ordinary owners is independent;
    actual owners are a sublist. This is the direct-summand step, with
    no appeal to generic independent projected vectors. -/
theorem assembled_owners_coefficients_zero [DecidableEq O] [Fintype O]
    {lam η d₁ d₂ : ℂ} (μ d : O → ℂ) (hlam : lam ≠ 0) (hη : η ≠ 1)
    (h : d₁ • mainB (O := O) (Tail := Tail) lam + d₂ • mainA η +
         ∑ k, d k • embedOrdinary k (μ k) = 0) :
    d₁ = 0 ∧ d₂ = 0 ∧ d = 0 := by
  have hmain : d₁ • conicB lam + d₂ • conicA η = 0 := by
    have ht := congrArg (LinearMap.fst ℂ (Fin 5 → ℂ) ((O → Fin 2 → ℂ) × Tail)) h
    simp only [map_add, map_smul, map_sum, map_zero, LinearMap.fst_apply] at ht
    simpa [mainB, mainA, embedOrdinary] using ht
  obtain ⟨h₁,h₂⟩ := owners_coefficients_zero hlam hη hmain
  refine ⟨h₁,h₂,?_⟩
  funext j
  change d j = 0
  let P : MainSpace O Tail →ₗ[ℂ] ℂ :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).comp
      ((LinearMap.proj (R := ℂ) (φ := fun _ : O => Fin 2 → ℂ) j).comp
        ((LinearMap.fst ℂ (O → Fin 2 → ℂ) Tail).comp
          (LinearMap.snd ℂ (Fin 5 → ℂ) ((O → Fin 2 → ℂ) × Tail))))
  have hcoord := congrArg P h
  simp only [map_add, map_smul, map_sum, map_zero] at hcoord
  change d₁ • (0 : ℂ) + d₂ • 0 +
    ∑ k, d k • ((if j = k then ordinaryMark (μ k) else 0) 0) = 0 at hcoord
  have hs (k : O) : d k • ((if j = k then ordinaryMark (μ k) else 0) 0) =
      if k = j then d k else 0 := by
    by_cases he : k = j
    · subst k
      simp [ordinaryMark]
    · have hf : j ≠ k := fun hEq => he hEq.symm
      simp [he, hf]
  simp only [smul_zero, zero_add] at hcoord
  simp_rw [hs] at hcoord
  simpa [Finset.sum_ite_eq'] using hcoord

#print axioms ordinary_eval_nonowner
#print axioms assembledColumn_surjective
#print axioms assembled_owners
#print axioms assembled_owners_coefficients_zero
end
end RectangularH3.FortyEight.Fourier.Main
