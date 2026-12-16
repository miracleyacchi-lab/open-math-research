import FortyEightGradedExit
import FortyEightMinorExit

/-! The arbitrary-plane exit, now with balanced maximal minors rather
than an isotropic frame. Neither a splitting nor full spark is needed
at the limiting configuration. -/
namespace RectangularH3.FortyEight
open Module
variable {a b c r E : ℕ}

def BalancedExit (a b E r : ℕ)
    (e : OwnerLabels (count a b E) ≃ Fin r) (x : Fin r × Fin a → ℂ) : Prop :=
  let P := parents (a := a) (b := b) (E := E) e x
  ∀ q₀ ≤ E/b, ∀ a₀ ≤ a, ∀ n H N ρ : ℕ, 0 < N → 0 < ρ →
  ∀ (outsideLabels : Fin N ↪ Fin r)
    (S : Submodule ℂ (Fin b → Fin a → ℂ)) (A : Matrix (Fin N) (Fin ρ) ℂ),
  finrank ℂ S = r + H →
  (∀ t : Fin r, (Pi.single (e.symm t).1 (fun i => x (t,i)) : Fin b → Fin a → ℂ) ∈ S) →
  MaximalBases A →
  ∀ scale Kmax Budget : ℝ, 0 < scale → 0 ≤ Kmax → 0 < B (n+1) q₀ a₀ →
  OutsideEvaluation (fun i => (e.symm (outsideLabels i)).1)
    (fun i l => x (outsideLabels i,l)) (fun j => P j ⊓ splitCut (graded S) j)
    (cutSize P (splitCut (graded S))) Kmax (n+1) →
  (finrank ℂ (incidence S (fun i l => x (outsideLabels i,l)) A) : ℝ) ≤ Budget →
  ¬ PointTest n b q₀ a₀ H N ρ scale Kmax Budget

theorem strict_balanced_exit (hs : Strict a b c) :
    ∃ e : OwnerLabels (count a b (deficit a b c)) ≃ Fin (expected a b c),
      Contact.Generic (fun x : Fin (expected a b c) × Fin a → ℂ =>
        LinearIndependent ℂ (fun t : Fin (expected a b c) => fun k : Fin a × Fin b =>
          x (t,k.1) * (if k.2 = (e.symm t).1 then 1 else 0)) ∧
        BalancedExit a b (deficit a b c) (expected a b c) e x) := by
  obtain ⟨e,he⟩ := strict_owner_products ℂ hs
  have hr := expected_pos_lt_product hs
  have hb : 0 < b := lt_of_lt_of_le (by have := hs.first; omega) hs.ordered₁
  have hE : deficit a b c + expected a b c = a*b := Nat.sub_add_cancel hr.2.le
  have hg := generic_no_mixed ℂ hb (count a b (deficit a b c)) e.toEmbedding
    (count_bound hb (by omega))
  refine ⟨e,(he.and hg).mono ?_⟩
  rintro x ⟨⟨hi, hd, _⟩, hm⟩
  refine ⟨hi,?_⟩
  let P := parents (a := a) (b := b) (E := deficit a b c) e x
  intro q₀ hq a₀ ha n H N ρ hn hr' t S A hdim hrad hmax
    scale Kmax Budget hscale hk hB heval hinc htest
  let Y := graded S
  have hcol : ∀ j, splitCut Y j ≤ P j := by
    apply owner_cuts Y _ (actualOwners _ e.toEmbedding x)
    intro j i
    have hw := hrad (e ⟨j,i⟩)
    rw [Equiv.symm_apply_apply] at hw
    exact graded_single S _ _ hw
  have hp : ∑ j, finrank ℂ (P j) = deficit a b c :=
    (Finset.sum_congr rfl (fun j _ => hd j)).trans (quota_sum hb)
  have hdata := minor_mixed_data P (splitCut Y) Y _ _ A hmax hr' heval
    (splitCut_vanishes Y P) ((Nat.cast_le.mpr (graded_incidence_le S _ A)).trans hinc)
  have hρ : dimR (LinearMap.range A.mulVecLin) = ρ := by
    unfold dimR
    rw [maximal_rank hmax]
  have hpos : 0 < dimR (LinearMap.range A.mulVecLin) := hρ.symm ▸ (by exact_mod_cast hr')
  apply hm q₀ hq a₀ ha n N hn _ _ _ _ Kmax Budget scale hpos hscale hB hk _ hdata
  change MixedTest _ (distinctProb (n+1) b)
    (gain (n+1) b ((B n q₀ a₀ : ℝ) / B (n+1) q₀ a₀)
      (B (n+1) q₀ a₀) (∑ j, cutSize P (splitCut Y) j) N / scale)
    (cost (n+1) b Kmax (∑ j, cutSize P (splitCut Y) j) / scale)
    (dimR (LinearMap.range A.mulVecLin) / scale)
    (Budget / (b * dimR (LinearMap.range A.mulVecLin)))
  rw [hρ,splitCut_cost Y P (graded_split S) ((graded_dimension S).trans hdim) hcol hp hE]
  exact htest

#print axioms strict_balanced_exit
end RectangularH3.FortyEight
