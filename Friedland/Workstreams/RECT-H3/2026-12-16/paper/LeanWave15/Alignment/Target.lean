import Coverage
import ResearchVerification.Friedland.BoundedGrid
import Mathlib.Algebra.Order.Floor.Div

/-!
# Rectangular H3: day-one assembly against the exact bounded-grid target

The inputs below are explicit propositions, not axioms or admitted lemmas.
This file proves that their genuine complex tangent witnesses imply the literal
official grid statement. Formalizing the individual geometric inputs remains
separate. See the manuscript's Proposition 2 and Section 4.
-/

namespace RectangularH3

open scoped Nat BigOperators

def expected (a b c : Nat) : Nat :=
  a * b * c ⌈/⌉ (a + b + c - 2)

def deficit (a b c : Nat) : Nat := a * b - expected a b c

def ComplexSpan (a b c r : Nat) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

def GridSpan (a b c r : Nat) : Prop :=
  let D := 2 * (a * b * c) + 1
  ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The literal official H3 target, not a generic-rank paraphrase. -/
def H3Exact : Prop :=
  ∀ a b c : Nat, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D,
    ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

/-- Reused arbitrary-three-axis grid interpolation; both the bound and
the quantifier order are exactly those of the official target. -/
theorem grid_of_complex {a b c r : Nat} (h : ComplexSpan a b c r) :
    GridSpan a b c r :=
  ResearchVerification.Friedland.BoundedGrid.bounded_of_witness h

theorem exact_iff_grid :
    H3Exact ↔ ∀ a b c : Nat, Strict a b c → GridSpan a b c (expected a b c) := by
  constructor
  · intro h a b c h₀
    exact h a b c h₀.first h₀.ordered₁ h₀.ordered₂ h₀.upper
  · intro h a b c ha hab hbc hc
    exact h a b c ⟨ha, hab, hbc, hc⟩

abbrev SpanAt (a b c : Nat) : Prop := ComplexSpan a b c (expected a b c)

/-- Exactly the sufficient-region statements required by the manuscript's
coverage theorem. This structure has no inhabitant asserted here. -/
structure PaperInputs : Prop where
  firstAxes : ∀ {a b c}, Strict a b c → a ≤ 12 → SpanAt a b c
  largeFirst : ∀ {a b c}, Strict a b c → 48 ≤ a → SpanAt a b c
  smallWide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  early : ∀ {a b c}, Strict a b c → c ≤ L a b + 4 → SpanAt a b c
  smallDeficit : ∀ {a b c}, Strict a b c → deficit a b c ≤ 3 * b → SpanAt a b c
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  outer : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 400 * a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b → b < 400 * a →
    L a b + 5 ≤ c → c ≤ L a b + b → SpanAt a b c
  projective : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b →
    L a b + b < c → SpanAt a b c
  centered : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    2 * L a b ≤ c + 5 → SpanAt a b c

theorem span_of_paper_inputs (p : PaperInputs) {a b c : Nat} (h : Strict a b c) :
    SpanAt a b c := by
  cases partition a b c (deficit a b c) with
  | firstAxes ha => exact p.firstAxes h ha
  | largeFirst ha => exact p.largeFirst h ha
  | smallWide ha ha' hb => exact p.smallWide h ha ha' hb
  | early hc => exact p.early h hc
  | smallDeficit hE => exact p.smallDeficit h hE
  | smallLower ha ha' hb hc hc' => exact p.smallLower h ha ha' hb hc hc'
  | smallUpper34 ha ha' hb hc he => exact p.smallUpper34 h ha ha' hb hc he
  | smallUpper35 ha ha' hb hb' hc he => exact p.smallUpper35 h ha ha' hb hb' hc he
  | outer ha ha' hb => exact p.outer h ha ha' hb
  | braid ha ha' hb hb' hc hc' => exact p.braid h ha ha' hb hb' hc hc'
  | projective ha ha' hb hc => exact p.projective h ha ha' hb hc
  | centered ha ha' hb hc hc' => exact p.centered h ha ha' hb hc hc'
  | upper47 ha ha' hb hc => exact p.upper47 h ha ha' hb hc

theorem official_of_paper_inputs (p : PaperInputs) : H3Exact :=
  exact_iff_grid.mpr (fun _ _ _ h => grid_of_complex (span_of_paper_inputs p h))

#print axioms grid_of_complex
#print axioms exact_iff_grid
#print axioms span_of_paper_inputs
#print axioms official_of_paper_inputs

end RectangularH3
