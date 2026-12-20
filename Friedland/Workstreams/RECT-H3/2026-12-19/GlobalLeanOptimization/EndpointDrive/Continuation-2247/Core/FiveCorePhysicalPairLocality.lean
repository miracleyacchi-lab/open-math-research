import FiveCoreActualSharedInput

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
variable {G : Type*} [DecidableEq G] {a : ℕ} {n r h : G → ℕ}

/-- A fixed pair receipt has exactly the input blocks used by the
original equations. No chart from an unselected block is read. -/
theorem physicalPair_locality
    (s t : G) (selected : Fin a → Prop)
    (x x' : ∀ g, Fin (r g) → Fin a → ℂ)
    (y y' : ∀ g, Fin (r g) → Fin (n g) → ℂ)
    (F F' : ∀ g, Matrix (Fin (h g)) (Fin a × Fin (n g)) ℂ)
    (hx : x s = x' s) (hy : y s = y' s) (hF : F t = F' t) :
    physicalPairMatrix x y F selected s t = physicalPairMatrix x' y' F' selected s t := by
  apply Matrix.ext
  intro row j
  rcases j with ⟨ν,k⟩
  cases row <;> simp only [physicalPairMatrix, hx,hy,hF]

/-- A witness on a selected ordered pair extends to all original factor
coordinates by zero elsewhere. In the diagonal case the two supplied
entries must be the same actual factor data; there is no shifted copy. -/
theorem extend_physical_pair_values
    (s t : G)
    (xs : Fin (r s) → Fin a → ℂ) (ys : Fin (r s) → Fin (n s) → ℂ)
    (xt : Fin (r t) → Fin a → ℂ) (yt : Fin (r t) → Fin (n t) → ℂ)
    (hx : ∀ E : s=t, E ▸ xs = xt)
    (hy : ∀ E : s=t, E ▸ ys = yt) :
    ∃ (x : ∀ g, Fin (r g) → Fin a → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
      x s = xs ∧ y s = ys ∧ x t = xt ∧ y t = yt := by
  let x (g : G) : Fin (r g) → Fin a → ℂ :=
    if E : s=g then E ▸ xs else if H : t=g then H ▸ xt else 0
  let y (g : G) : Fin (r g) → Fin (n g) → ℂ :=
    if E : s=g then E ▸ ys else if H : t=g then H ▸ yt else 0
  refine ⟨x,y,by simp [x],by simp [y],?_,?_⟩
  · by_cases H : s=t
    · simpa only [x,H,dif_pos] using hx H
    · simp [x,H]
  · by_cases H : s=t
    · simpa only [y,H,dif_pos] using hy H
    · simp [y,H]

#print axioms physicalPair_locality
#print axioms extend_physical_pair_values
end RectangularH3.FiveCorePoles.Cotangent
