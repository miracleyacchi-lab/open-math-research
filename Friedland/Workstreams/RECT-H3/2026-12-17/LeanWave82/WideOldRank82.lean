import WideBridgeSupport81
import FlagOwners34

/-! Upper bound on the actual old equations before fresh radial
supplementation. The bridge replacement consumes one slot, not two. -/
namespace RectangularH3.FortyEight.Wide67
open Module
noncomputable section
variable {a b c r s : ℕ} {ι : Type} [Fintype ι]

def fixedSpan82 (z : TripleMarks28 r a b c → ℂ) (owners : Fin s ↪ Fin r)
    (ordinary : ι → Pair31 a b) (normalized : Pair31 a b) :
    Submodule ℂ (Pair31 a b) :=
  LinearMap.range (batchSum33 z owners) ⊔
    Submodule.span ℂ (Set.range (Sum.elim ordinary (fun _ : Unit => normalized)))

/-- Include all genuine owner arms, actual ordinary products, and just
one prescribed row at the shared center. Extra fixed radials can occupy
distinct ordinary slots; the original center radial is not also appended. -/
theorem fixedSpan_bound82 (z : TripleMarks28 r a b c → ℂ) (owners : Fin s ↪ Fin r)
    (hx : LinearIndependent ℂ (xMark28 z ∘ owners))
    (ordinary : ι → Pair31 a b) (normalized : Pair31 a b)
    (S : Submodule ℂ (Pair31 a b)) (hS : S ≤ fixedSpan82 z owners ordinary normalized) :
    finrank ℂ S + s*s ≤ s*(a+b) + Fintype.card ι + 1 := by
  let A := LinearMap.range (batchSum33 z owners)
  let B := Submodule.span ℂ (Set.range
    (Sum.elim ordinary (fun _ : Unit => normalized)))
  have hle : finrank ℂ S ≤ finrank ℂ (A ⊔ B : Submodule ℂ (Pair31 a b)) :=
    Submodule.finrank_mono hS
  have ha : finrank ℂ A + s*s ≤ s*(a+b) := batch_bound33 z owners hx
  have hb : finrank ℂ B ≤ Fintype.card ι + 1 := by
    simpa only [B,Set.finrank,Fintype.card_sum,Fintype.card_unit] using
      (finrank_range_le_card (R := ℂ) (Sum.elim ordinary (fun _ : Unit => normalized)))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

/-- A rank bound proved on any nonempty polynomial open is a bound
at every specialization of the very same polynomial matrix. -/
theorem uniform_old_rank82 {σ P Q : Type} [Fintype P] [Fintype Q]
    (M : Matrix P Q (MvPolynomial σ ℂ)) (d : ℕ)
    (h : Contact.Generic (fun z => Gale.rankC (M.map (MvPolynomial.eval z)) ≤ d))
    (z : σ → ℂ) : Gale.rankC (M.map (MvPolynomial.eval z)) ≤ d := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨_,h₁,h₂⟩ := ((Gale.generic_rank_ge M z).and h).nonempty
  exact h₁.trans h₂

#print axioms uniform_old_rank82
#print axioms fixedSpan_bound82
end
end RectangularH3.FortyEight.Wide67
