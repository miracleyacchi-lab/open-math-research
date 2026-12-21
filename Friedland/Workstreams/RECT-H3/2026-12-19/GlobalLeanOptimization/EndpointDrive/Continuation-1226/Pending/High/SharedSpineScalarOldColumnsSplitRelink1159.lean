import SharedSpineNormalAffineGenuineSchubertRelink1159

namespace RectangularH3.SharedSpine

/-- Keep the first f old numeric H columns exactly; label the remaining
columns by the genuine non-owner first-row indices. -/
theorem affine_scalar_old_columns_split
    {I : Type} [Fintype I] [DecidableEq I] {f d : ℕ}
    (hfd : f ≤ d) (owner : I)
    (hcard : Fintype.card {i : I // i ≠ owner} = d-f) :
    ∃ e : Fin f ⊕ {i : I // i ≠ owner} ≃ Fin d, ∀ j, e (.inl j) = Fin.castLE hfd j := by
  let e₀ := Fintype.equivFinOfCardEq hcard
  let e₁ := (Equiv.sumCongr (Equiv.refl (Fin f)) e₀).trans finSumFinEquiv
  let e₂ : Fin (f+(d-f)) ≃ Fin d := Fin.castOrderIso (Nat.add_sub_of_le hfd)
  refine ⟨e₁.trans e₂,?_⟩
  intro j
  apply Fin.ext
  rfl

#print axioms affine_scalar_old_columns_split
end RectangularH3.SharedSpine
