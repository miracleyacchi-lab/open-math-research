import ResearchVerification.Friedland.BoundedGrid

/-! Exact rectangular H2 statement, mirrored from the upstream definition
at blob e14cfa345c4ce68b585750a8d302e50e45d18b4e.
The unconditional target is NOT asserted in this module. -/
namespace ResearchVerification.Friedland.RectH2

open scoped Nat BigOperators

def expected (b c : ℕ) : ℕ :=
  3*b*c ⌈/⌉ (3+b+c-2)

theorem expected_eq (b c : ℕ) :
    expected b c = 3*b*c ⌈/⌉ (b+c+1) := by
  unfold expected
  rw [show 3+b+c-2=b+c+1 by omega]

/-- The original three-arm affine tangent span, with one common tuple
of actual factors fixed before the arbitrary tensor. -/
def ActualSpan (I J K R : Type) [Fintype R] : Prop :=
  ∃ X : R → I → ℂ, ∃ Y : R → J → ℂ, ∃ Z : R → K → ℂ,
    ∀ T : I → J → K → ℂ,
      ∃ u : R → I → ℂ, ∃ v : R → J → ℂ, ∃ w : R → K → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i*(Y t j*Z t k) +
          X t i*(v t j*Z t k) + X t i*(Y t j*w t k))

abbrev ComplexWitness (b c r : ℕ) : Prop :=
  ActualSpan (Fin 3) (Fin b) (Fin c) (Fin r)

/-- Literal bounded-grid witness: D=2*(3*b*c)+1, not an unbounded
integer witness, generic rank equality, or a tensor-dependent tuple. -/
def BoundedWitness (b c r : ℕ) : Prop :=
  let D := 2*(3*b*c)+1
  ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D,
    ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
          ∃ w : Fin r → Fin c → ℂ,
            ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
              ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
              ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

def H2Exact : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    BoundedWitness b c (expected b c)

/-- Paper §6, last paragraph: use the existing arbitrary-three-axis
quadratic polynomial bound. Its degree and quantifiers are unchanged. -/
theorem bounded_of_complex {b c r : ℕ} (h : ComplexWitness b c r) :
    BoundedWitness b c r :=
  BoundedGrid.bounded_of_witness h

theorem exact_of_complex
    (h : ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
      ComplexWitness b c (expected b c)) : H2Exact := by
  intro b c hb hbc hc
  exact bounded_of_complex (h b c hb hbc hc)

/-- Forget the coordinate bound without changing the common
factor tuple or the quantifier order. This lets the already
bounded ordered-floor theorem enter the original complex assembly. -/
theorem complex_of_bounded {b c r : ℕ} (h : BoundedWitness b c r) :
    ComplexWitness b c r := by
  obtain ⟨x,y,z,hspan⟩ := h
  exact ⟨fun t i => ((x t i).val:ℂ),
    fun t j => ((y t j).val:ℂ),
    fun t k => ((z t k).val:ℂ),hspan⟩

#print axioms complex_of_bounded
#print axioms expected_eq
#print axioms bounded_of_complex
#print axioms exact_of_complex
end ResearchVerification.Friedland.RectH2
