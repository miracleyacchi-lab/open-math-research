import ProjectiveCellWitness109
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! Fixed flags in the shared-cell branch of FOLDED_CROSSES §3.
Each primary owner's actual annihilator plane charges its cell exactly
once. This forms a linear containing space of the true fixed-flag fibre. -/
namespace RectangularH3.Projective
open Matrix Module LinearMap
noncomputable section
set_option linter.unusedSectionVars false

variable {K H L C W : Type*} [Field K] [Fintype H] [Fintype L] [Fintype C] [Fintype W]

/-- Frames of actual annihilator planes give surjective tests: extend
a desired functional on the plane, and use finite-dimensional biduality. -/
def planeTests {g : ℕ} (F : Submodule K (Module.Dual K (W → K)))
    (b : Basis (Fin g) K F) : (W → K) →ₗ[K] (Fin g → K) :=
  LinearMap.pi (fun i => (b i).val)

theorem plane_tests_onto {g : ℕ} (F : Submodule K (Module.Dual K (W → K)))
    (b : Basis (Fin g) K F) : Function.Surjective (planeTests F b) := by
  classical
  intro u
  let h : F →ₗ[K] K := b.constr K u
  obtain ⟨f,hf⟩ := LinearMap.exists_extend h
  refine ⟨(Module.evalEquiv K (W → K)).symm f,?_⟩
  funext i
  change (b i).val ((Module.evalEquiv K (W → K)).symm f) = u i
  rw [Module.apply_evalEquiv_symm_apply]
  exact (LinearMap.congr_fun hf (b i)).trans (b.constr_basis K u i)

def primaryFlagEval {g : ℕ} (es : H ↪ C)
    (q : H → (W → K) →ₗ[K] (Fin g → K)) :
    (Retained (radialMarks (L:=L) es) → W → K) →ₗ[K]
      (Retained (radialMarks (L:=L) es) → Fin g → K) :=
  LinearMap.pi fun t => (q (primaryOwner t.val)).comp (LinearMap.proj t)

theorem primary_flag_onto {g : ℕ} (es : H ↪ C) (q : H → (W → K) →ₗ[K] (Fin g → K))
    (hq : ∀ h, Function.Surjective (q h)) :
    Function.Surjective (primaryFlagEval (L:=L) es q) := by
  intro u
  choose z hz using fun (t : Retained (radialMarks (L:=L) es)) =>
    hq (primaryOwner t.val) (u t)
  exact ⟨z,funext hz⟩

def uncurryRecord {T : Type*} (z : T → W → K) : W × T → K := fun (w,t) => z t w

theorem fixed_flag_fibre_in_kernel [DecidableEq H] [DecidableEq L] [DecidableEq C]
    {g : ℕ} (es : H ↪ C) (q : H → (W → K) →ₗ[K] (Fin g → K))
    (z : Retained (radialMarks (L:=L) es) → W → K)
    (hz : ∀ h, ∀ v ∈ Set.range (restoredPair (L:=L) es (uncurryRecord z) h).mulVec, q h v = 0) :
    z ∈ LinearMap.ker (primaryFlagEval (L:=L) es q) := by
  have hpoint (t : Retained (radialMarks (L:=L) es)) :
      primaryFlagEval es q z t = 0 :=
    incidence_retains_primary_cells es (uncurryRecord z) q hz t
  exact LinearMap.mem_ker.mpr (funext hpoint)

/-- Exact dimension of the containing fixed-flag fibre. This counts
physical cells, including each shared cross exactly once. -/
theorem primary_flag_fibre_cost {g : ℕ} (es : H ↪ C) (q : H → (W → K) →ₗ[K] (Fin g → K))
    (hq : ∀ h, Function.Surjective (q h)) :
    let n := Fintype.card H * (Fintype.card C + Fintype.card L - 1)
    finrank K (LinearMap.ker (primaryFlagEval (L:=L) es q)) + n*g = n*Fintype.card W := by
  classical
  dsimp only
  have hr := (primaryFlagEval (L:=L) es q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (primary_flag_onto es q hq),finrank_top] at hr
  have hc : finrank K (Retained (radialMarks (L:=L) es) → Fin g → K) =
      Fintype.card (Retained (radialMarks (L:=L) es))*g := by
    rw [Module.finrank_pi_fintype]
    simp
  have hd : finrank K (Retained (radialMarks (L:=L) es) → W → K) =
      Fintype.card (Retained (radialMarks (L:=L) es))*Fintype.card W := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [hc,hd,retained_cell_count] at hr
  exact (Nat.add_comm _ _).trans hr

/-- Any linear family in the true fixed-flag incidence therefore
loses at least the stated number of independent equations. -/
theorem fixed_flag_fibre_upper [DecidableEq H] [DecidableEq L] [DecidableEq C]
    (es : H ↪ C) (F : H → Submodule K (Module.Dual K (W → K)))
    (g : ℕ) (hg : ∀ h, finrank K (F h) = g)
    (S : Submodule K (Retained (radialMarks (L:=L) es) → W → K))
    (hS : ∀ z ∈ S, ∀ h, ∀ v ∈ Set.range (restoredPair (L:=L) es (uncurryRecord z) h).mulVec,
      ∀ f : F h, f.val v = 0) :
    let n := Fintype.card H * (Fintype.card C + Fintype.card L - 1)
    finrank K S + n*g ≤ n*Fintype.card W := by
  classical
  dsimp only
  let b (h : H) : Basis (Fin g) K (F h) := by
    letI : Module.Free K (F h) := Module.Free.of_divisionRing K (F h)
    exact Module.finBasisOfFinrankEq K (F h) (hg h)
  let q (h : H) : (W → K) →ₗ[K] (Fin g → K) := planeTests (F h) (b h)
  have h := primary_flag_fibre_cost (L:=L) es q (fun h => plane_tests_onto (F h) (b h))
  have hle : S ≤ LinearMap.ker (primaryFlagEval es q) := by
    intro z hz
    apply fixed_flag_fibre_in_kernel es q z
    intro h v hv
    funext i
    change (b h i).val v = 0
    exact hS z hz h v hv (b h i)
  exact (Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans_eq h

#print axioms fixed_flag_fibre_in_kernel
#print axioms primary_flag_fibre_cost
#print axioms fixed_flag_fibre_upper
end
end RectangularH3.Projective
