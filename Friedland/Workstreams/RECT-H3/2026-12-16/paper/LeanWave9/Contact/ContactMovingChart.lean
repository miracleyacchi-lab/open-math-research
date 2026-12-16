import ContactMinorSections

namespace RectangularH3.Contact
open Polynomial
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Coordinates of the restriction of the fixed quotient by T to an
actual polynomial graph of S, along one parameter tangent direction. -/
structure MovingContactChart (S T : Submodule K V) (D : V →ₗ[K] V) where
  r : ℕ
  a : ℕ
  b : ℕ
  q : V →ₗ[K] (Fin r ⊕ Fin a → K)
  hq : LinearMap.ker q = T
  e : S ≃ₗ[K] (Fin r ⊕ Fin b → K)
  t : K
  A : Matrix (Fin r) (Fin r) K[X]
  B : Matrix (Fin r) (Fin b) K[X]
  C : Matrix (Fin a) (Fin r) K[X]
  E : Matrix (Fin a) (Fin b) K[X]
  pivot : A.det.eval t ≠ 0
  bordered : ∀ i j, (Matrix.fromBlocks A
    (fun k (_ : Unit) => B k j) (fun (_ : Unit) k => C i k)
    (fun (_ : Unit) (_ : Unit) => E i j)).det = 0
  value : ∀ x : S, (evalMatrix t (Matrix.fromBlocks A B C E)).mulVec (e x) = q x.val
  velocity : ∀ x : S, (jetMatrix t (Matrix.fromBlocks A B C E)).mulVec (e x) = q (D x.val)

theorem MovingContactChart.sections {S T : Submodule K V} {D : V →ₗ[K] V}
    (c : MovingContactChart S T D) :
    ∀ x ∈ S ⊓ T, ∃ y ∈ T, y - D x ∈ S :=
  moving_intersection_section_from_minors S T D c.q c.hq c.e c.t c.A c.B c.C c.E
    c.pivot c.bordered c.value c.velocity

/-- For moving intersections supplied by their actual local
constant-rank charts, the fresh-product quotient transfers the lower
bound on motion rank and performs all conormal cuts concurrently. -/
theorem projected_record_from_moving_charts
    {A B P I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [Infinite K] [FiniteDimensional K V]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (S : Submodule K V) (T : I → Submodule K V)
    (F : J → Submodule K (Module.Dual K V)) (n : ℕ)
    (hd : ∀ i, finrank K ↥(S ⊔ T i) + n ≤ finrank K V) (hn : n ≤ finrank K V)
    (hc : Finset.univ.sup (fun i => S ⊓ T i) = S)
    (D : P →ₗ[K] (V →ₗ[K] V))
    (hChart : ∀ p i, Nonempty (MovingContactChart S (T i) (D p)))
    (c : ℕ) (hC : c ≤ finrank K (LinearMap.range (graphDerivative S D))) :
    ∃ s : List (A ⊕ B → K), s.length = n ∧
      let l := s.map (Q ∘ freshProduct)
      let B₀ := prefixSpan (K := K) l
      let π := B₀.mkQ
      finrank K B₀ = n ∧
      (∀ i, Function.Injective (π.comp (S ⊔ T i).subtype)) ∧
      Finset.univ.sup (fun i => (S.map π).comap π ⊓ T i) = S ∧
      (∀ j, finrank K (cutList (F j) l) = finrank K (F j) - n) ∧
      c ≤ finrank K (LinearMap.range (projectedGraphDerivative π S D)) := by
  apply projected_record_fixed_motion Q hQ S T F n hd hn hc D _ c hC
  intro p i
  obtain ⟨ch⟩ := hChart p i
  exact ch.sections

#print axioms projected_record_from_moving_charts
end RectangularH3.Contact
