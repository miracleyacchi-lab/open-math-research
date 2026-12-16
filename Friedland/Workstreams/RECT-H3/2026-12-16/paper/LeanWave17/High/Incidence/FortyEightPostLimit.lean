import FortyEightSplitExit

/-! Specialize the mixed contradiction to the balanced owners of a
strict H3 input. The outside list now uses the actual first marks and
their assigned labels, not additional free variables. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r E : ℕ}

def parents (e : OwnerLabels (count a b E) ≃ Fin r) (x : Fin r × Fin a → ℂ) :=
  fun j => ownerPlane (actualOwners (count a b E) e.toEmbedding x j)

def PostLimit (a b E r : ℕ)
    (e : OwnerLabels (count a b E) ≃ Fin r) (x : Fin r × Fin a → ℂ) : Prop :=
  let P := parents (a := a) (b := b) (E := E) e x
  ∀ q₀ ≤ E/b, ∀ a₀ ≤ a, ∀ n H N ρ : ℕ, 0 < N → 0 < ρ →
  ∀ (outsideLabels : Fin N ↪ Fin r)
    (S : Submodule ℂ (Fin b → Fin a → ℂ)) (A : Matrix (Fin N) (Fin ρ) ℂ)
    (d : Fin b → ℂ), Function.Injective d → Stable S d → finrank ℂ S = r + H →
  (∀ t : Fin r, (Pi.single (e.symm t).1 (fun i => x (t,i)) : Fin b → Fin a → ℂ) ∈ S) →
  UnitTight A →
  ∀ scale Kmax Budget : ℝ, 0 < scale → 0 ≤ Kmax → 0 < B (n+1) q₀ a₀ →
  OutsideEvaluation (fun i => (e.symm (outsideLabels i)).1)
    (fun i l => x (outsideLabels i,l)) (fun j => P j ⊓ splitCut S j)
    (cutSize P (splitCut S)) Kmax (n+1) →
  (finrank ℂ (incidence S (fun i l => x (outsideLabels i,l)) A) : ℝ) ≤ Budget →
  ¬ PointTest n b q₀ a₀ H N ρ scale Kmax Budget

theorem strict_post_limit (hs : Strict a b c) :
    ∃ e : OwnerLabels (count a b (deficit a b c)) ≃ Fin (expected a b c),
      Contact.Generic (fun x : Fin (expected a b c) × Fin a → ℂ =>
        LinearIndependent ℂ (fun t : Fin (expected a b c) => fun k : Fin a × Fin b =>
          x (t,k.1) * (if k.2 = (e.symm t).1 then 1 else 0)) ∧
        PostLimit a b (deficit a b c) (expected a b c) e x) := by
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
  intro q₀ hq a₀ ha n H N ρ hn hr' t S A d hinj hstable hdim hrad hunit
    scale Kmax Budget hscale hk hB heval hinc htest
  have hcol : ∀ j, splitCut S j ≤ P j := by
    apply owner_cuts S _ (actualOwners _ e.toEmbedding x)
    intro j i
    have hw := hrad (e ⟨j,i⟩)
    rw [Equiv.symm_apply_apply] at hw
    exact hw
  have hp : ∑ j, finrank ℂ (P j) = deficit a b c :=
    (Finset.sum_congr rfl (fun j _ => hd j)).trans (quota_sum hb)
  exact split_exit P S _ _ A hm hq ha hcol hp hE
    (split_of_stable S hinj hstable) hdim hunit hn hr' hk hscale hB heval hinc htest

#print axioms strict_post_limit
end
end RectangularH3.FortyEight
