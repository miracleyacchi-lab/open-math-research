import FourierPositiveDispatch131
import ShortBatch131

/-! Final stationary Fourier connection: capacity allocation, local
witnesses in all three cases, and true coded-arm genericity. -/
namespace RectangularH3.FortyEight.Mixed
open RectangularH3.FortyEight.Mixed.Fourier129
open RectangularH3.FortyEight.FourierShort MvPolynomial
noncomputable section

theorem stationary_fourier_code_open131 {a b c : ℕ} (ha : 10 ≤ a)
    (hs : Strict a b c) (hc : L a b < c) :
    Contact.Generic (fun z : Raw (expected a b c) a b c => Function.Injective (codedSecond z)) := by
  obtain ⟨P⟩ := FourierAllocation129.exists_of_strict ha hs hc
  apply P.code_open_of_short_batches131 ha hs.ordered₁
  intro i _ _ hwidth hroom ha'
  let p := P.width i
  let g := deficit a b c/b
  let s := P.rem131 i
  have hg : 0 < g := P.qpos
  have hp : 0 < p := P.width_pos i
  let _ : NeZero p := ⟨hp.ne'⟩
  let _ : NeZero b := ⟨(hp.trans hwidth).ne'⟩
  have hg' : g-1+1 = g := by omega
  have hroom' : p+(g-1)*p ≤ b := by
    calc
      p+(g-1)*p = (g-1+1)*p := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm p]
      _ = g*p := by rw [hg']
      _ ≤ b := hroom
  have ha'' : g-1+4 ≤ a := by omega
  have hr : expected a b c ≤ a*b := by
    rw [←fourier_rank_expected129 ha hs.ordered₁]
    exact Nat.sub_le _ _
  have hbudget := P.cap_budget i
  rw [P.cap_split131 i] at hbudget
  have hlo := P.cap_lt i
  rw [P.cap_split131 i] at hlo
  have huse : Fintype.card (Labels P.owner131 i) ≤ g*p+s := by
    rw [←Fintype.card_congr (P.labelsAt131 i),Fintype.card_fin]
    simpa only [P.cap_split131 i] using P.fits i
  have hs' : s ≤ p := (P.rem_lt131 i).le
  have hlo' : (g-1+1)*p+s ≤ expected a b c := by rw [hg']; exact hlo.le
  have huse' : Fintype.card (Labels P.owner131 i) ≤ (g-1+1)*p+s := by rwa [hg']
  have hbudget' : ((g-1+1)*p+s)*b ≤ p*(a*b-expected a b c) := by rwa [hg']
  obtain ⟨pivot,z,hz,_⟩ := short_nonintegral_batch131 (P.slots131 i) hwidth hroom'
    ha'' hs' huse' hlo' hr hbudget'
  exact ⟨pivot,z,hz⟩

#print axioms stationary_fourier_code_open131
end
end RectangularH3.FortyEight.Mixed
