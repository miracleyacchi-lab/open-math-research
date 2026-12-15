import ResearchVerification.Friedland.RectH2.ExactTarget

/-! The strict H3 target is mirrored from the upstream reduction
blob e14cfa345c4ce68b585750a8d302e50e45d18b4e.
No claim of its unconditional proof is made here. The inclusive
upper endpoint is kept in a separate statement. -/
namespace ResearchVerification.Friedland.RectH3

open scoped Nat BigOperators

def expected (a b c : ℕ) : ℕ :=
  a*b*c ⌈/⌉ (a+b+c-2)

abbrev ComplexWitness (a b c r : ℕ) : Prop :=
  RectH2.ActualSpan (Fin a) (Fin b) (Fin c) (Fin r)

def BoundedWitness (a b c r : ℕ) : Prop :=
  let D := 2*(a*b*c)+1
  ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D,
    ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
          ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
            T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
              ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
              ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

def H3Exact : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    BoundedWitness a b c (expected a b c)

def H3Complex : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    ComplexWitness a b c (expected a b c)

def H3Inclusive : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c ≤ (a-1)*(b-1) →
    BoundedWitness a b c (expected a b c)

def UpperBoundaryComplex : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c = (a-1)*(b-1) →
    ComplexWitness a b c (expected a b c)

theorem bounded_of_complex {a b c r : ℕ} (h : ComplexWitness a b c r) :
    BoundedWitness a b c r :=
  BoundedGrid.bounded_of_witness h

theorem complex_of_bounded {a b c r : ℕ} (h : BoundedWitness a b c r) :
    ComplexWitness a b c r := by
  obtain ⟨x,y,z,hspan⟩ := h
  exact ⟨fun t i => ((x t i).val : ℂ),
    fun t j => ((y t j).val : ℂ),
    fun t k => ((z t k).val : ℂ),hspan⟩

/-- The formal official target reduces exactly to a single common complex
tangent spanning configuration at the critical number of points. -/
theorem exact_iff_complex : H3Exact ↔ H3Complex := by
  constructor
  · intro h a b c ha hab hbc hc
    exact complex_of_bounded (h a b c ha hab hbc hc)
  · intro h a b c ha hab hbc hc
    exact bounded_of_complex (h a b c ha hab hbc hc)

/-- A separate endpoint proof suffices to extend the strict target. -/
theorem inclusive_of_strict_and_boundary (hs : H3Exact) (he : UpperBoundaryComplex) :
    H3Inclusive := by
  intro a b c ha hab hbc hc
  rcases lt_or_eq_of_le hc with hlt | heq
  · exact hs a b c ha hab hbc hlt
  · exact bounded_of_complex (he a b c ha hab hbc heq)

#print axioms bounded_of_complex
#print axioms complex_of_bounded
#print axioms exact_iff_complex
#print axioms inclusive_of_strict_and_boundary

end ResearchVerification.Friedland.RectH3
