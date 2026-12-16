import CornerG59

namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {I B C : Type*}
def slope (h : Fin n) : ℂ := h.val
theorem slope_sub_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    slope i - slope j ≠ 0 :=
  sub_ne_zero.mpr (fun e => h (Fin.ext (Nat.cast_injective e)))

/-- For a fixed first row i, hold its own tilt and the reference j₀ tilt
at zero. Choose all other tilts to prescribe both strip derivative
vectors of the difference column j − j₀ independently. -/
theorem arbitrary_tilt {n : ℕ} (i j₀ : Fin n)
    (F : Fin n → B → ℂ) (G : Fin n → C → ℂ) :
    ∃ u : Fin n → B → ℂ, ∃ v : Fin n → C → ℂ,
      (∀ j, j ≠ i → j ≠ j₀ → ∀ l,
        (u j l-u i l)/(slope j-slope i) -
          (u j₀ l-u i l)/(slope j₀-slope i) = F j l) ∧
      (∀ j, j ≠ i → j ≠ j₀ → ∀ l,
        (v j l-v i l)/(slope j-slope i) -
          (v j₀ l-v i l)/(slope j₀-slope i) = G j l) := by
  classical
  refine ⟨fun j l => if j=i ∨ j=j₀ then 0 else F j l*(slope j-slope i),
    fun j l => if j=i ∨ j=j₀ then 0 else G j l*(slope j-slope i), ?_, ?_⟩
  · intro j hi hj l
    simp [hi,hj,mul_div_cancel_right₀ _ (slope_sub_ne hi)]
  · intro j hi hj l
    simp [hi,hj,mul_div_cancel_right₀ _ (slope_sub_ne hi)]

/-- Precisely the endpoint leak coefficient for the old third arm:
the old direction preserving vanishing at j is zⱼ, and its projection
at i is the slope difference sⱼ−sᵢ. -/
theorem endpoint_leak {n : ℕ} (i j l : Fin n) (hij : j ≠ i) (hjl : j ≠ l)
    (η : ℂ) :
    (η * (slope j - slope l)) / (slope j - slope i) =
      η * ((slope j - slope l) / (slope j - slope i)) ∧
    (slope j - slope l) / (slope j - slope i) ≠ 0 := by
  exact ⟨mul_div_assoc _ _ _,div_ne_zero (slope_sub_ne hjl) (slope_sub_ne hij)⟩

#print axioms arbitrary_tilt
#print axioms endpoint_leak
end
end RectangularH3.G59
