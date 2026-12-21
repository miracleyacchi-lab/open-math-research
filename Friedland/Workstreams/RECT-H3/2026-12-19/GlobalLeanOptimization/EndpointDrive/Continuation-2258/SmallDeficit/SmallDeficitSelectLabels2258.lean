import NormalSum

namespace RectangularH3.SmallDeficit

/-- The finite *original label bank* of projected Y vectors spans the
quotient, so it contains n distinct labels with independent images.
This does not assume an independent test in a different frame. -/
theorem select_independent_labels2258
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {I : Type*} [Fintype I] (v : I → V)
    (hv : Submodule.span K (Set.range v) = ⊤)
    {n : ℕ} (hn : n ≤ Module.finrank K V) :
    ∃ e : Fin n ↪ I, LinearIndependent K (v ∘ e) := by
  classical
  obtain ⟨J, g, hg, hspan, hi⟩ := exists_linearIndependent' K v
  let inst : Fintype J := Fintype.ofInjective g hg
  let b : Module.Basis J K V := Module.Basis.mk hi (hspan.trans hv).ge
  have hc : n ≤ Fintype.card J := by
    rw [← Module.finrank_eq_card_basis b]
    exact hn
  let f := Fintype.equivFin J
  let p : Fin n → J := fun i => f.symm (Fin.castLE hc i)
  have hp : Function.Injective p := by
    intro i j hij
    have he := f.symm.injective hij
    exact Fin.ext (congrArg (fun k : Fin (Fintype.card J) => k.val) he)
  exact ⟨⟨g ∘ p, hg.comp hp⟩, hi.comp p hp⟩

#print axioms select_independent_labels2258
end RectangularH3.SmallDeficit
