import HConormal
import RawGConormal

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {T P A C : Type*} [Fintype P] [DecidableEq P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

/-- Honest simultaneous conormal elimination for the three pure marks.
The third-space geometry is the only construction still supplied to
this theorem: span(I,W), Z marks modulo span I, and the two-slot quotient.
No rank surrogate remains. -/
theorem raw_chart_annihilator
    (g0 g1 h0 h1 : A) (hA : Submodule.span ℂ ({g0,g1,h0,h1} : Set A) = ⊤)
    (I : P → C) (W : Fin 3 → C) (Z : Option P → C)
    (recv : Fin 3 → T → Option P)
    (lam : P → ℂ) (hLam : Function.Injective lam) (s : Option P → ℂ) (hs : Function.Injective s)
    (hG : ∀ k, Contact.Generic (MarkBlock (recv k) s lam))
    (hzMark : ∀ k i, Z (recv k i) - W k ∈ Submodule.span ℂ (Set.range I))
    (hTop : Submodule.span ℂ (Set.range I ∪ Set.range W) = ⊤)
    (color : P → Fin 2) (hWitness : ∃ v, HKills color s v)
    (π : C →ₗ[ℂ] (Fin 2 → ℂ)) (S : (Fin 2 → ℂ) →ₗ[ℂ] C)
    (hS : Function.RightInverse S π)
    (hz : π.ker ≤ Submodule.span ℂ (Set.range Z))
    (hI : ∀ p, π (I p) = pAxis (color p)) :
    ∃ v : SharedVar P → ℂ, ∀ F : Probes ℂ A (P → ℂ) C,
      Annihilates F (fun p => g1+lam p • g0) pAxis I →
      Annihilates F (fun j => h0+s j • h1+sharedV v j • g0) (sharedRel v) Z →
      F=0 := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨v,hg,hh,hspan⟩ :=
    ((Contact.generic_forall hG).and ((h_open color s hWitness).and shared_y_span)).nonempty
  refine ⟨v,?_⟩
  intro F aI aJ
  obtain ⟨G0,G1⟩ := g_raw_conormal F I W Z recv lam s hLam hs v hg aI aJ hzMark hTop
  obtain ⟨H0,H1⟩ := h_conormal F I Z lam s hs v color hh hspan aI aJ G0 π S hS hz hI
  apply LinearMap.ext; intro a
  apply LinearMap.ext; intro b
  apply LinearMap.ext; intro c
  change F a b c=0
  have ha : a ∈ Submodule.span ℂ ({g0,g1,h0,h1} : Set A) := by rw [hA]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact G0 b c
    · exact G1 b c
    · exact H0 b c
    · exact H1 b c
  · simp
  · intro x y _ _ hx hy
    simp [hx,hy]
  · intro r x _ hx
    simp [hx]

#print axioms raw_chart_annihilator
end
end RectangularH3.OneSided
