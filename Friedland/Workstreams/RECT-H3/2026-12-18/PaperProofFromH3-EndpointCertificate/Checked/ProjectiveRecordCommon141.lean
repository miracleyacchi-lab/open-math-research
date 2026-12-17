import ProjectiveCommonMaxima141

/-! Restrict a separately realized projective record chart to the same
actual support/marker gate locus. Explicit record-chart polynomiality
and rank-d witness are inputs, not hidden general-position premises. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I A B C D : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem actual_record_density_with_common_maxima141
    (d : ℕ) (hRank : ∀ s : MarkedState141 K I A B C, s.jac.rank≤d)
    (chart : MarkedState141 K I A B C → Prop)
    (ρ : MarkedState141 K I A B C → (D → K))
    (hOpen : ∀ f : MvPolynomial D K,
      PolyOpenTest141 (fun s => chart s ∧ MvPolynomial.eval (ρ s) f≠0))
    (hWitness : ∀ f : MvPolynomial D K, f≠0 →
      ∃ s, s.good d ∧ chart s ∧ MvPolynomial.eval (ρ s) f≠0) :
    ∀ f : MvPolynomial D K, f≠0 →
      ∃ a : MarkedState141 K I A B C, a.good d ∧ chart a ∧ MvPolynomial.eval (ρ a) f≠0 ∧
        (∀ s : MarkedState141 K I A B C, s.good d →
          (conormalMatrix139 s.f).rank ≤ (conormalMatrix139 a.f).rank) ∧
        ∀ i : I, ∀ s : MarkedState141 K I A B C, s.good d →
          (markerTest140 (s.x i) (s.y i)*conormalMatrix139 s.f).rank ≤
          (markerTest140 (a.x i) (a.y i)*conormalMatrix139 a.f).rank := by
  intro f hf
  obtain ⟨b,hb,hB⟩ := hWitness f hf
  obtain ⟨a,ha,⟨hA,hfA⟩,hp,hm⟩ := actual_support_marker_simultaneous_maxima141
    (fun s => chart s ∧ MvPolynomial.eval (ρ s) f≠0) (hOpen f) d hRank b hb hB
  exact ⟨a,ha,hA,hfA,hp,hm⟩

#print axioms actual_record_density_with_common_maxima141
end
end RectangularH3.Projective
