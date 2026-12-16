import ShortJoint
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {A Q : Type*} [Fintype A]
def rowAt [DecidableEq A] (i : A) (f : Q → ℂ) : A × Q → ℂ :=
  fun (j,q) => if j=i then f q else 0
theorem all_rows [DecidableEq A] (S : Submodule ℂ (A × Q → ℂ))
    (h : ∀ i f, rowAt i f ∈ S) : S = ⊤ := by
  apply top_unique
  intro f _
  have hsum := S.sum_mem (t := Finset.univ) (fun i _ => h i (fun q => f (i,q)))
  convert hsum using 1
  funext ⟨i,q⟩
  simp [rowAt,eq_comm]
#print axioms all_rows
end
end RectangularH3.G59
