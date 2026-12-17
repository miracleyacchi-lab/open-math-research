import PaperGaleLiftRank83
import Mathlib.Data.Nat.Find

/-! Global maximal rank on one actual fixed marked domain. In particular
an affine variation of its coefficients never has larger rank. -/
namespace RectangularH3.Paper
open Matrix Module
variable {K V I H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] [Fintype H]

theorem exists_fixed_gale_max84 (L : I → Submodule K V) :
    ∃ G : Matrix H I K, ∀ D : Matrix H I K,
      finrank K (LinearMap.range (galeLabels83 D L)) ≤
        finrank K (LinearMap.range (galeLabels83 G L)) := by
  classical
  let rank (G : Matrix H I K) := finrank K (LinearMap.range (galeLabels83 G L))
  let b := finrank K (H → V)
  let feasible (d : ℕ) := ∃ G : Matrix H I K, rank G=d
  have hb (G : Matrix H I K) : rank G≤b := Submodule.finrank_le _
  have hr := Nat.findGreatest_spec (P:=feasible) (hb 0) (show feasible (rank 0) from ⟨0,rfl⟩)
  obtain ⟨G,hG⟩ := hr
  refine ⟨G,fun D => ?_⟩
  change rank D ≤ rank G
  rw [hG]
  exact Nat.le_findGreatest (hb D) ⟨D,rfl⟩

#print axioms exists_fixed_gale_max84
end RectangularH3.Paper
