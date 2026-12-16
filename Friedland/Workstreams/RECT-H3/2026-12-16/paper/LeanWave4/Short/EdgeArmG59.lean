import TiltG59
import ShortLocal
import BalancedEdges
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
def transverse {n : ℕ} (i : Fin n) (q : Bool → ℂ) : ℂ :=
  q true - slope i * q false

theorem edge_arm {n : ℕ} (i j : Fin n) (hne : i ≠ j) (x y : ℂ) :
    ∃ q : Bool → ℂ, transverse i q = x ∧ transverse j q = y :=
  ShortJoint.edge_pair i j hne x y

/-- Actual old-C arm with first factor e_i+e_j, tested in the
row-dependent transverse direction. One arm can prescribe the two
endpoint coefficients independently, and gives no third contribution. -/
theorem independent_edges {n r : ℕ} {D : Type*}
    (edge : Fin r → Bool → Fin n) (hne : ∀ t, edge t false ≠ edge t true)
    (y : Fin r → D → ℂ) (w : Fin r → Bool → ℂ) :
    ∃ q : Fin r → Bool → ℂ, ∀ (i : Fin n) (j : D),
      (∑ t, ((if edge t false = i then 1 else 0) +
        (if edge t true = i then 1 else 0)) * (y t j * transverse i (q t))) =
        ∑ t, ((if edge t false = i then w t false else 0) +
          (if edge t true = i then w t true else 0)) * y t j := by
  classical
  choose q h₁ h₂ using fun t => edge_arm _ _ (hne t) (w t false) (w t true)
  refine ⟨q,?_⟩
  intro i j
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : edge t false = i
  · have h' : edge t true ≠ i := (h ▸ (hne t).symm)
    simpa [h,h',mul_comm] using congrArg (fun s => y t j * s) (h ▸ h₁ t)
  · by_cases h' : edge t true = i
    · simpa [h,h',mul_comm] using congrArg (fun s => y t j * s) (h' ▸ h₂ t)
    · simp [h,h']

#print axioms independent_edges
end
end RectangularH3.G59
