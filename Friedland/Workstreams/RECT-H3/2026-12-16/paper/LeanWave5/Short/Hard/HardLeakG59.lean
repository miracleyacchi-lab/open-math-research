import OldArmsG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {a b : ℕ}

/-- A donor coefficient is tunable in a common direction while its donor
and recipient quotient data stay fixed. The scalar leakage is an affine
function with nonzero slope; use 0 or 1, not a rank search. -/
theorem tunable_leak (A B α δ F : ℂ) (hα : α ≠ 0) (hδ : δ ≠ 0) (hF : F ≠ 0) :
    ∃ t : ℂ, α * (A + t*δ) * F + B ≠ 0 := by
  by_cases h : α * A * F + B = 0
  · refine ⟨1,?_⟩
    have hn := mul_ne_zero (mul_ne_zero hα hδ) hF
    intro hz
    apply hn
    linear_combination hz - h
  · exact ⟨0,by simpa using h⟩

/-- The exact leakage after moving a reserved edge from eᵢ+eⱼ to
eᵢ+eⱼ+ηeₗ. The arm used at the donor vanishes transversely at j. -/
theorem moved_edge_projection (i j l : Fin a) (hi : j ≠ i) (hl : j ≠ l)
    (η : ℂ) :
    ∃ q : Bool → ℂ, transverse i q = 1 ∧ transverse j q = 0 ∧
      η * transverse l q = η * ((slope j-slope l)/(slope j-slope i)) ∧
      (slope j-slope l)/(slope j-slope i) ≠ 0 := by
  let q e := addVec (slope j) e / (slope j-slope i)
  have hh (k : Fin a) : transverse k q = (slope j-slope k)/(slope j-slope i) := by
    simp only [transverse,q,addVec, Bool.false_eq_true,↓reduceIte,div_eq_mul_inv,one_mul]
    ring
  refine ⟨q,?_,?_,?_,div_ne_zero (slope_sub_ne hl) (slope_sub_ne hi)⟩
  · rw [hh,div_self (slope_sub_ne hi)]
  · rw [hh,sub_self,zero_div]
  · rw [hh]

/-- Adding a direction in a common old span preserves both tested quotient
vectors. The proof is algebraic and does not assume complements. -/
theorem common_direction {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D R : Submodule ℂ W) (w : W) (hD : w ∈ D) (hR : w ∈ R)
    (x y : W) (s t : ℂ) :
    D.mkQ (x + s • w) = D.mkQ x ∧ R.mkQ (y + t • w) = R.mkQ y := by
  have hd : w ∈ LinearMap.ker D.mkQ := by rwa [Submodule.ker_mkQ]
  have hr : w ∈ LinearMap.ker R.mkQ := by rwa [Submodule.ker_mkQ]
  constructor
  · rw [map_add,map_smul, LinearMap.mem_ker.mp hd,smul_zero,add_zero]
  · rw [map_add,map_smul, LinearMap.mem_ker.mp hr,smul_zero,add_zero]

#print axioms moved_edge_projection
#print axioms tunable_leak
#print axioms common_direction
end
end RectangularH3.G59
