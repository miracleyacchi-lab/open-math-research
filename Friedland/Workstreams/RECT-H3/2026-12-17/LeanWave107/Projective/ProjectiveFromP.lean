import ProjectiveRawRealization
import ProjectiveTransport
/-! PROJECTIVE_RECORD (P) implies a common full-rank actual record differential.
Each output is allowed completely different quotas and local witnesses.
Only the labels of the actual shared raw chart are fixed across outputs. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false

abbrev Anchor (k : ℕ) := Option (Fin (k-1))
abbrev Tail (a k : ℕ) := Fin (a-k)
abbrev QBlock {C : Type} (q : C → ℕ) (j : C) := Fin (q j)
abbrev Outside {C : Type} (a : ℕ) (q : C → ℕ) (j : C) := Fin (a-q j)

/-- Numerical clause (P), written without subtracting in ℕ where the
untruncated capacity might be negative. -/
def QuotasP {I : Type} [Fintype I] (a k d : ℕ) (q p u : I → ℕ) : Prop :=
    (∀ j, p j ≤ min (q j) (k-1)) ∧ (∀ j, u j ≤ a-k) ∧
    (∀ j, p j+u j+d ≤ a) ∧ (∀ j, p j+u j+(k-q j)*(d-1)+1 ≤ a) ∧
    (k-1)^2 ≤ ∑ j,p j ∧ (k-1)*d*(a-k) ≤ ∑ j,u j

theorem realize_output_from_gates (K : Type*) [Field K] [Infinite K]
    {C : Type} [Fintype C] [DecidableEq C] {a k d n : ℕ}
    (e : Option (Fin n) ≃ C) (q : C → ℕ) (p u : Fin n → ℕ)
    (hk : 2 ≤ k) (hka : k < a) (hkn : k-1 ≤ n)
    (hr : 1 ≤ q (e none)) (hq : ∀ i, q i ≤ d)
    (hh : QuotasP a k d (fun j => q (e (some j))) p u)
    (es : Anchor k ↪ C)
    (eb : ∀ j, Outside a q j ⊕ QBlock q j ≃ Axis (Anchor k) (Tail a k)) :
    ∃ t : ChartInputs (Anchor k) (Tail a k) C K (QBlock q),
    ∃ M : Matrix (Axis (Anchor k) (Tail a k) × C) (Axis (Anchor k) (Tail a k) × C) K,
      (rawChart es eb t).basis * M = 1 ∧
      Function.Surjective (localRows (actualMatrix (rawChart es eb t) M) (e none)).mulVec := by
  classical
  let q' := fun j => q (e (some j))
  obtain ⟨hp,hu,hwidth,hcost,hsp,hsu⟩ := hh
  obtain ⟨aa,tt,F,w,x,hw,hx,hn⟩ := one_output_gates K p u q' hk hka hr (hq _)
    hp hu (fun j => hq _) hwidth hcost hsp hsu
  let U (j : Fin n) := Fin (a-q' j-u j)
  let B (j : Fin n) := Fin (u j)
  let O₀ := Outside a q (e none)
  let eo : ∀ i, OwnerAt U B O₀ i ≃ Outside a q (e i) := by
    intro i
    cases i with
    | none => exact Equiv.refl _
    | some j =>
      change Fin (a-q' j-u j) ⊕ Fin (u j) ≃ Fin (a-q' j)
      apply Fintype.equivFinOfCardEq
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      have hm : q' j ≤ d := hq _
      have := hwidth j
      omega
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k-1)) ≤ Fintype.card (Fin n) by simpa using hkn)
  obtain ⟨t,M,hM,hs⟩ := raw_realize_local
    (pulledSelection e es) (pulledSlots e eo eb) F x aa tt w hw h hx hn
  exact transport_output e eo es eb none t M hM hs

/-- Complete simultaneous differential conclusion of PROJECTIVE_RECORD §4.
Strictly a matrix theorem: no nonlinear dominance or incidence step is
included. In particular existence of a global choice is a conclusion,
not a hypothesis. -/
theorem projective_differential_from_P (K : Type*) [Field K] [Infinite K]
    {a b k d : ℕ} (q : Fin b → ℕ)
    (hk : 3 ≤ k) (hka : k < a) (hab : a ≤ b)
    (hpos : ∀ i, 1 ≤ q i) (hq : ∀ i, q i ≤ d)
    (hP : ∀ i : Fin b, ∃ p u : {j : Fin b // j ≠ i} → ℕ,
      QuotasP a k d (fun j => q j.val) p u)
    (es : Anchor k ↪ Fin b)
    (eb : ∀ j, Outside a q j ⊕ QBlock q j ≃ Axis (Anchor k) (Tail a k)) :
    ∃ t : ChartInputs (Anchor k) (Tail a k) (Fin b) K (QBlock q),
    ∃ M : Matrix (Axis (Anchor k) (Tail a k) × Fin b) (Axis (Anchor k) (Tail a k) × Fin b) K,
      chartGood t ∧ (rawChart es eb t).basis * M = 1 ∧
      Function.Surjective (actualMatrix (rawChart es eb t) M).mulVec := by
  classical
  apply projective_common_chart es eb
  intro i
  obtain ⟨p,u,hp,hu,hwidth,hcost,hsp,hsu⟩ := hP i
  let I := {j : Fin b // j ≠ i}
  let n := Fintype.card I
  let v := (Fintype.equivFin I).symm
  let e := (Equiv.optionCongr v).trans (Equiv.optionSubtypeNe i)
  have hn : k-1 ≤ n := by
    have hh := Fintype.card_congr e
    change Fintype.card (Option (Fin n)) = Fintype.card (Fin b) at hh
    rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin] at hh
    omega
  have hv : QuotasP a k d (fun j => q (e (some j))) (p ∘ v) (u ∘ v) :=
    ⟨fun j => hp (v j),fun j => hu (v j),fun j => hwidth (v j),fun j => hcost (v j),
     (v.sum_comp p).symm ▸ hsp,(v.sum_comp u).symm ▸ hsu⟩
  exact realize_output_from_gates K e q _ _ (by omega) hka hn (hpos i) hq hv es eb

#print axioms realize_output_from_gates
#print axioms projective_differential_from_P
end
end RectangularH3.Projective
