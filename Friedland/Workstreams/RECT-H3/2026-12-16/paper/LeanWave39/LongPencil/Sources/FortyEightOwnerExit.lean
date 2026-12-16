import FortyEightCutBox

/-! A common generic first-mark open suffices for all allowed mixed boxes
and all correlated cuts. Only geometry of the balanced incidence,
outside evaluation and the pointwise numerical certificate remain. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {K : Type*} [Field K] {a b c r : ℕ}

def NoMixed (P : Fin b → Submodule K (Dual K (Fin a → K))) (q : ℕ) : Prop :=
  ∀ q₀ ≤ q, ∀ a₀ ≤ a, ∀ n N : ℕ, 0 < N →
  ∀ (owner : Fin N → Fin b) (x : Fin N → Fin a → K)
    (C : Fin b → Submodule K (Dual K (Fin a → K))) (code : Submodule K (Fin N → K)),
  ∀ Kmax Budget scale : ℝ, 0 < dimR code → 0 < scale → 0 < B (n+1) q₀ a₀ → 0 ≤ Kmax →
    MixedTest (n+1) (distinctProb (n+1) b)
      (gain (n+1) b ((B n q₀ a₀ : ℝ) / B (n+1) q₀ a₀)
        (B (n+1) q₀ a₀) (∑ j, cutSize P C j) N / scale)
      (cost (n+1) b Kmax (∑ j, cutSize P C j) / scale)
      (dimR code / scale) (Budget / (b * dimR code)) →
    ¬ MixedData P C owner x code (n+1) Kmax Budget

theorem no_mixed_of_joint [Infinite K] {q : ℕ} (hb : 0 < b)
    (P : Fin b → Submodule K (Dual K (Fin a → K)))
    (f : Fin b → Fin q → Dual K (Fin a → K))
    (hf : ∀ i j, f i j ∈ P i) (hg : Joint a f) : NoMixed P q := by
  intro q₀ hq a₀ ha n N hN owner x C code Kmax Budget scale hr hs hB hk ht hd
  apply actual_exit P C owner x code (n := n+1) (B := (B (n+1) q₀ a₀ : ℝ))
    (Bp := (B n q₀ a₀ : ℝ)) hb hr hs (by exact_mod_cast hB) (Nat.cast_nonneg _)
    hk (by simpa using hN) (box_product P C f hf hg ha hq) _ hd
  simpa only [Fintype.card_fin] using ht

theorem generic_no_mixed (K : Type*) [Field K] [Infinite K]
    {q : ℕ} (hb : 0 < b)
    (p : Fin b → ℕ) (e : OwnerLabels p ↪ Fin r) (hp : ∀ i, p i + q ≤ a) :
    Contact.Generic (fun x : Fin r × Fin a → K =>
      NoMixed (fun j => ownerPlane (actualOwners p e x j)) q) := by
  let A := actualOwners (a := a) p e (MvPolynomial.X (R := K))
  apply (generic_owner_lists p hp A (owners_free p e)).mono
  rintro x ⟨f,hf,hg⟩
  apply no_mixed_of_joint hb _ f _ hg
  intro i j
  have h : (A i).map (MvPolynomial.eval x) = actualOwners p e x i := by
    ext k l
    simp [A, actualOwners]
  rw [← h]
  exact hf i j

theorem strict_no_mixed (K : Type*) [Field K] [Infinite K] (h : Strict a b c) :
    ∃ e : OwnerLabels (count a b (deficit a b c)) ≃ Fin (expected a b c),
      Contact.Generic (fun x : Fin (expected a b c) × Fin a → K =>
        NoMixed (fun j => ownerPlane
          (actualOwners (count a b (deficit a b c)) e.toEmbedding x j))
          (deficit a b c / b)) := by
  have hr := expected_pos_lt_product h
  have ha := h.first
  have hb : 0 < b := lt_of_lt_of_le (by omega) h.ordered₁
  have hE : deficit a b c + expected a b c = a*b := Nat.sub_add_cancel hr.2.le
  let e := Fintype.equivOfCardEq (count_card hb hr.1 hE)
  exact ⟨e, generic_no_mixed K hb _ e.toEmbedding (count_bound hb (by omega))⟩

#print axioms no_mixed_of_joint
#print axioms generic_no_mixed
#print axioms strict_no_mixed
end
end RectangularH3.FortyEight
