import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi

/-! Charge each genuinely retained record cell exactly once. The moving
flag derivative may add any linear term in the flag coordinates;
the unchanged free record cells still make the constraint map onto. -/
namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap

noncomputable section
variable {K I H V X : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup X] [Module K X] [Fintype I]

def coreCellEval275 {g : ℕ} (owner : I → H)
    (q : H → V →ₗ[K] (Fin g → K)) : (I → V) →ₗ[K] (I → Fin g → K) :=
  LinearMap.pi fun i => (q (owner i)).comp (LinearMap.proj i)

omit [FiniteDimensional K V] [Fintype I] in
theorem core_cell_eval_onto275 {g : ℕ} (owner : I → H)
    (q : H → V →ₗ[K] (Fin g → K)) (hq : ∀ h, Function.Surjective (q h)) :
    Function.Surjective (coreCellEval275 owner q) := by
  intro w
  choose v hv using fun i => hq (owner i) (w i)
  exact ⟨v,funext hv⟩

def coreCellLinearize275 {g : ℕ} (owner : I → H)
    (q : H → V →ₗ[K] (Fin g → K)) (motion : X →ₗ[K] (I → Fin g → K)) :
    ((I → V) × X) →ₗ[K] (I → Fin g → K) :=
  (coreCellEval275 owner q).coprod motion

omit [FiniteDimensional K V] [Fintype I] in
theorem core_cell_linearize_onto275 {g : ℕ} (owner : I → H)
    (q : H → V →ₗ[K] (Fin g → K)) (hq : ∀ h, Function.Surjective (q h))
    (motion : X →ₗ[K] (I → Fin g → K)) :
    Function.Surjective (coreCellLinearize275 owner q motion) := by
  intro w
  obtain ⟨v,hv⟩ := core_cell_eval_onto275 owner q hq w
  exact ⟨(v,0),by simpa [coreCellLinearize275] using hv⟩

theorem core_cell_charge_count275 {g : ℕ} :
    finrank K (I → Fin g → K) = Fintype.card I*g := by
  classical
  rw [Module.finrank_pi_fintype]
  simp

/-- At a fixed actual flag, every annihilating cell family loses
one full g-dimensional block of freedom per distinct retained cell. -/
theorem core_fixed_cell_fibre275 {g : ℕ} (owner : I → H)
    (q : H → V →ₗ[K] (Fin g → K)) (hq : ∀ h, Function.Surjective (q h))
    (F : Submodule K (I → V))
    (hF : ∀ z ∈ F, ∀ i, q (owner i) (z i) = 0) :
    finrank K F + Fintype.card I*g ≤ Fintype.card I*finrank K V := by
  classical
  have hh : F ≤ LinearMap.ker (coreCellEval275 owner q) := by
    intro z hz
    exact LinearMap.mem_ker.mpr (funext (hF z hz))
  have hr := (coreCellEval275 owner q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (core_cell_eval_onto275 owner q hq),finrank_top,
    core_cell_charge_count275] at hr
  have hc : finrank K (I → V)= Fintype.card I*finrank K V := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [hc] at hr
  exact (Nat.add_le_add_right (Submodule.finrank_mono hh) _).trans_eq
    ((Nat.add_comm _ _).trans hr)

#print axioms core_cell_linearize_onto275
#print axioms core_fixed_cell_fibre275
end
end RectangularH3.FortyEight.SmallWide
