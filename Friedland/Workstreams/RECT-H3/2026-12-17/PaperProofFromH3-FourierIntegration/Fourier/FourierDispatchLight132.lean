
import FourierProviderSpec132
import FourierPlanBatches131

/-! All allocation and dispatch are elaborated without either
geometric construction in the import graph. -/
namespace RectangularH3.FortyEight.Mixed
open RectangularH3.FortyEight.Mixed.Fourier129 MvPolynomial
noncomputable section

theorem stationary_of_providers132 (main : MainGeometry132) (short : ShortGeometry132)
    {a b c : ℕ} (ha : 10 ≤ a) (hs : Strict a b c) (hc : L a b < c) :
    Contact.Generic (fun z : Raw (expected a b c) a b c => Function.Injective (codedSecond z)) := by
  obtain ⟨P⟩ := FourierAllocation129.exists_of_strict ha hs hc
  apply P.code_open_of_positive_batches131 ha hs.ordered₁
  intro i hrem
  let p := P.width i
  let g := deficit a b c / b
  let s := P.rem131 i
  have hp : 0 < p := P.width_pos i
  have hpb : p ≤ b := P.width_le i
  have hg : 0 < g := P.qpos
  have hsp : s < p := P.rem_lt131 i
  have hr : expected a b c ≤ a*b := by
    rw [←fourier_rank_expected129 ha hs.ordered₁]
    exact Nat.sub_le _ _
  have hlo : g*p+s ≤ expected a b c := by
    have h := P.cap_lt i
    rw [P.cap_split131 i] at h
    exact h.le
  have hbudget : (g*p+s)*b ≤ p*(a*b-expected a b c) := by
    have h := P.cap_budget i
    rwa [P.cap_split131 i] at h
  have huse : Fintype.card (Labels P.owner131 i) ≤ g*p+s := by
    rw [←Fintype.card_congr (P.labelsAt131 i),Fintype.card_fin]
    simpa only [P.cap_split131 i] using P.fits i
  have hlegal : 2*g+3 ≤ a ∨ (p<b ∧ g*p≤b ∧ g+3≤a) := P.legal i
  rcases hlegal with ha' | ⟨hwidth,hroom,ha'⟩
  · exact main (P.slots131 i) hp hpb hg hrem hsp ha' hr hlo hbudget huse
  · exact short (P.slots131 i) hp hwidth hg hroom hrem hsp ha' hr hlo hbudget huse

#print axioms stationary_of_providers132
end
end RectangularH3.FortyEight.Mixed
