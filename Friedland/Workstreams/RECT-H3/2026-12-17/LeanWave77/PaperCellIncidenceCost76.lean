import PaperCrossCost76
import Mathlib.LinearAlgebra.Dimension.Constructions
open scoped BigOperators
namespace RectangularH3.Paper
open Module
section
variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]

def cellEval76 (I : C → Type*) (f : ∀ c, I c → Module.Dual K V) :
    (C → V) →ₗ[K] (∀ c, I c → K) :=
  LinearMap.pi (fun c => (LinearMap.pi (f c)).comp (LinearMap.proj c))

theorem cellEval_onto76 [FiniteDimensional K V] (I : C → Type*)
    (f : ∀ c, I c → Module.Dual K V) (hf : ∀ c, LinearIndependent K (f c)) :
    Function.Surjective (cellEval76 I f) := by
  classical
  intro y
  choose v hv using fun c => eval_independent_duals76 (f c) (hf c) (y c)
  exact ⟨v,funext hv⟩

theorem cellEval_exact_cost76 [FiniteDimensional K V] [Fintype C]
    (I : C → Type*) [∀ c, Fintype (I c)]
    (f : ∀ c, I c → Module.Dual K V) (hf : ∀ c, LinearIndependent K (f c)) :
    finrank K (LinearMap.ker (cellEval76 I f)) + (∑ c, Fintype.card (I c)) =
      Fintype.card C * finrank K V := by
  have h := (cellEval76 I f).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (cellEval_onto76 I f hf), finrank_top,
    Module.finrank_pi_fintype K,Module.finrank_pi_fintype K] at h
  simpa only [Module.finrank_fintype_fun_eq_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.add_comm,Nat.cast_id] using h
end
#print axioms cellEval_onto76
#print axioms cellEval_exact_cost76
end RectangularH3.Paper
