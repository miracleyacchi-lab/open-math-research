import EarlyComplementPivots97
import EarlyCyclicPivotPlan97

namespace RectangularH3.EarlyTransport46
open Matrix
open Centered.AmbientCharge

/-- The normalized full-pivot/third-quotient chart of FIRST_GAP §1 is
nonempty for the same original cyclic roster used by packet transport.
Every minor needed for restricting any incoming full-kernel chart is
nonzero at this one literal configuration. -/
theorem cyclic_moment_chart97 {a b c r : ℕ} (M : Fin a → ℕ)
    (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (noFix : ∀ g, next g ≠ g)
    (bm : ∀ g, M g ≤ b)
    (ct : ∀ g, M g + M (next.symm g) ≤ c)
    (cap : ∀ g, b ≤ M g + M (next.symm g)) :
    ∃ (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
      (F : ∀ g, Matrix (Fin b) (Fin (b-M g)) ℂ)
      (H : ∀ g, Matrix (Fin c) (Fin (c-(M g+M (next.symm g)))) ℂ),
      (∀ g, Packet.QuotientSplit (labelRows y (cyclicPivotLabel97 roster g)) (F g)) ∧
      (∀ g, Packet.QuotientSplit (labelRows z (cyclicThirdLabel97 roster next g)) (H g)) ∧
      (∀ g, Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
        vecMul B (labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F g))) ∧
      (∀ g (k : Fin (b-M g) ↪ Fin (M (next.symm g))),
        ((labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F g).submatrix k id).det ≠ 0) := by
  let own := cyclicPivotLabel97 roster
  let inc := fun g => own (next.symm g)
  let thd := fun g => (⟨cyclicThirdLabel97 roster next g,
    cyclic_third_labels_inj97 roster next noFix g⟩ :
    Fin (M g + M (next.symm g)) ↪ Fin r)
  have hd : ∀ g i j, own g i ≠ inc g j := by
    intro g i j h
    have he : g = next.symm g := congrArg Sigma.fst (roster.injective h)
    exact noFix g ((congrArg next he).trans (next.apply_symm_apply g))
  exact simultaneous_moment_complement97 M (fun g => M (next.symm g))
    (fun g => M g + M (next.symm g)) own inc thd hd bm ct cap

#print axioms cyclic_moment_chart97
end RectangularH3.EarlyTransport46
