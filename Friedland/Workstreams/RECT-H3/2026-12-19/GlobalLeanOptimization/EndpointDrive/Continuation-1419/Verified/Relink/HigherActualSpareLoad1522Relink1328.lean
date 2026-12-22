import HigherActualSpareRowSum1522Relink1328
import HigherActualT0JoinedKernelRelink1300

namespace RectangularH3.LowDeficit

/-- Scalar offset sums keep their original load after all spare rows
are present. The base coefficient is extended by zero to *the same*
spare labels, and the chosen slot's actual spare contribution is
exactly its original private-owner prescription. -/
theorem higher_actual_spare_load1522
    {I Y W : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (G : I ⊕ Fin n → Y →ₗ[ℂ] W)
    (hG : ∀ i, G (.inl i) = F i)
    (s : Fin n) (o : Fin 3 → I) (v : Fin 3 → Y) (scale : ℂ)
    (hs : ∀ l, G (.inr s) (v l) = scale • F (o l) (v l))
    (base : I → ℂ) :
    let base' : I ⊕ Fin n → ℂ := Sum.elim base (fun _ => 0)
    (∑ l, (G (.inr s) (v l) + ∑ i, base' i • G i (v l))) =
      ∑ l, (scale • F (o l) (v l) + ∑ i, base i • F i (v l)) := by
  dsimp only
  apply Finset.sum_congr rfl
  intro l _
  simp [hs,hG,Fintype.sum_sum_type]

#print axioms higher_actual_spare_load1522
end RectangularH3.LowDeficit
