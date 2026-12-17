import WideOwnersProof93
import WideUniformSchedule92

/-! Intersect the actual owner-coordinate independence test and the actual
fresh-label correction open on the same ambient mark configuration. -/
namespace RectangularH3.FortyEight.Wide67
open Matrix Module MvPolynomial
noncomputable section
variable {a b r : ℕ} {η J : Type} [Fintype J]

theorem simultaneous_owner_corrections93
    (O C : J → Finset (Fin r)) (I : J → Type) [∀ j, Fintype (I j)]
    (s : J → ℕ) (o : ∀ j, Fin (s j) ↪ {i : Fin r // i ∈ O j})
    (ha : ∀ j, s j ≤ a) (hb : ∀ j, s j ≤ b)
    (A : ∀ j, PairPolys a b (I j) (PriorCoordinates a b (O j) η))
    (cap : ∀ j, Contact.Generic (fun z => finrank ℂ (oldSpace (A j) z) + (C j \ O j).card ≤ a*b)) :
    let D := fun j => genericFixedSchedule92 (C j) (O j) (A j) (cap j)
    Contact.Generic (fun z : RawMarks a b r η → ℂ =>
      (∀ j,
        LinearIndependent ℂ ((ownerFirst88 (o j)).map (eval (z ∘ priorEmbedding (O j)))).col ∧
        LinearIndependent ℂ ((ownerSecond93 (o j)).map (eval (z ∘ priorEmbedding (O j)))).col) ∧
      ∀ (j : J) (F : Pair31 a b →ₗ[ℂ] ℂ) (value : Fin (D j).n → ℂ),
        ∃ G : Pair31 a b →ₗ[ℂ] ℂ,
          (∀ x ∈ (D j).space z, G x = F x) ∧
          (∀ i, G ((D j).radials z i) = value i)) := by
  dsimp only
  exact (Contact.generic_forall fun j =>
      generic_pull (priorEmbedding (O j)) (two_axes_owners_open93 (o j) (ha j) (hb j))).and
    (ActualSchedule.actual_correct fun j => genericFixedSchedule92 (C j) (O j) (A j) (cap j))

#print axioms simultaneous_owner_corrections93
end
end RectangularH3.FortyEight.Wide67
