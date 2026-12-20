import FiveCorePhysicalPairLocality

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
variable {G L : Type*} [DecidableEq G] [DecidableEq L]
variable {a : ℕ} {n r h : G → ℕ}

/-- Renaming a two-label canonical receipt in an arbitrary finite roster
preserves every physical row, including precisely the diagonal first arm. -/
theorem physicalPair_restrict_labels
    (ι : L → G) (hi : Function.Injective ι) (s t : L) (selected : Fin a → Prop)
    (x : ∀ g, Fin (r g) → Fin a → ℂ)
    (y : ∀ g, Fin (r g) → Fin (n g) → ℂ)
    (F : ∀ g, Matrix (Fin (h g)) (Fin a × Fin (n g)) ℂ) :
    physicalPairMatrix x y F selected (ι s) (ι t) =
      physicalPairMatrix (n := n ∘ ι) (r := r ∘ ι) (h := h ∘ ι)
        (fun g => x (ι g)) (fun g => y (ι g)) (fun g => F (ι g)) selected s t := by
  classical
  apply Matrix.ext
  intro row j
  rcases j with ⟨ν,k⟩
  cases row with
  | snd u j => rfl
  | fst u i =>
    by_cases H : t=s
    · subst t
      by_cases V : ν=u
      · subst ν
        simp only [physicalPairMatrix,dite_true,if_true]
        rfl
      · simp only [physicalPairMatrix,dite_true,V,if_false]
    · have HG : ι t ≠ ι s := fun he => H (hi he)
      simp only [physicalPairMatrix,H,HG,dite_false]
  | omitted i j l => rfl
  | chosen i j l => rfl

#print axioms physicalPair_restrict_labels
end RectangularH3.FiveCorePoles.Cotangent
