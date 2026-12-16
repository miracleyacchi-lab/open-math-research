import CombineG59
namespace RectangularH3.G59
noncomputable section
variable {b c a d : ℕ}

/-- A complete local row specialization in the easy G59 budget. Its
hypotheses describe the actual incident old arms, new owner arms, and
new A arms at this row. No linear independence at the chosen point
remains as a hypothesis. -/
theorem easy_row (h : b-d+(c-d) ≤ a-2)
    (i j₀ : Fin a) (hj₀ : j₀ ≠ i)
    (E : Fin (a-2) ≃ {j : Fin a // j ≠ i ∧ j ≠ j₀})
    (ε : ℂ) (he : ε ≠ 0) :
    ∃ y : Fin d → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
      ∃ u : Fin a → Fin b → ℂ, ∃ v : Fin a → Fin c → ℂ,
        ∀ S : Submodule ℂ (CornerRow b c → ℂ),
          (∀ s, strip (y s) 0 ∈ S) → (∀ s, strip 0 (z s) ∈ S) →
          (∀ U V, ownStrip U V ∈ S) →
          radial ε 0 0 (u i) (v i) ∈ S →
          pivotY ε (v i) ∈ S → pivotZ ε (u i) ∈ S →
          (∀ j, j ≠ i → radial ε (slope j-slope i) (slope j-slope i) (u j) (v j) ∈ S) →
          S = ⊤ := by
  classical
  obtain ⟨y,z,U,V,hfill⟩ := fill_rows b c d (a-2) h
  let y' (j : Fin a) (l : Fin b) : ℂ :=
    if hj : j ≠ i ∧ j ≠ j₀ then U (E.symm ⟨j,hj⟩) l else 0
  let z' (j : Fin a) (l : Fin c) : ℂ :=
    if hj : j ≠ i ∧ j ≠ j₀ then V (E.symm ⟨j,hj⟩) l else 0
  obtain ⟨u,v,hu,hv⟩ := arbitrary_tilt i j₀ y' z'
  refine ⟨y,z,u,v,?_⟩
  intro S H₁ H₂ Hown H₀ Hy Hz Hr
  have hq (j : Fin a) (hj : j ≠ i) :=
    quot_mem S ε (slope j-slope i) (slope j-slope i)
      (slope_sub_ne hj) (slope_sub_ne hj) (u i) (u j) (v i) (v j) (Hr j hj) H₀ Hy Hz
  have hd (t : Fin (a-2)) : strip (U t) (V t) ∈ S := by
    let j := E t
    have hh₁ := fun l => hu j.val j.property.1 j.property.2 l
    have hh₂ := fun l => hv j.val j.property.1 j.property.2 l
    have eq₁ : (fun l => (u j.val l-u i l)/(slope j.val-slope i) -
          (u j₀ l-u i l)/(slope j₀-slope i)) = U t := by
      funext l
      rw [hh₁]
      simp [y',j,(E t).property]
    have eq₂ : (fun l => (v j.val l-v i l)/(slope j.val-slope i) -
          (v j₀ l-v i l)/(slope j₀-slope i)) = V t := by
      funext l
      rw [hh₂]
      simp [z',j,(E t).property]
    have hh := exact_difference S ε (slope j.val-slope i) (slope j.val-slope i)
      (slope j₀-slope i) (slope j₀-slope i) he Hown
      (u i) (u j.val) (u j₀) (v i) (v j.val) (v j₀)
      (hq _ j.property.1) (hq _ hj₀)
    rwa [eq₁,eq₂] at hh
  have hstrip := combine_strips S y z U V H₁ H₂ hd hfill
  exact row_top S Hown hstrip ε _ _ (slope_sub_ne hj₀) (slope_sub_ne hj₀)
    (u i) (u j₀) (v i) (v j₀) (Hr j₀ hj₀) H₀ Hy Hz
#print axioms easy_row
end
end RectangularH3.G59
