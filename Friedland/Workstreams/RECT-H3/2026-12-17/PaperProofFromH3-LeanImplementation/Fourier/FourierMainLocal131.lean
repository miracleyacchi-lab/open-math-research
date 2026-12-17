import FourierMainHandoff131
import FourierMainCount131

/-! Actual supported one-batch witness for every nonintegral main-width
capacity. The inputs are only the paper's arithmetic and slot-count
hypotheses; all roots, site charts, rosters and arm coefficients are proved. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
open RectangularH3.FortyEight.Mixed RectangularH3.FortyEight.Mixed.Fourier129
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129 RectangularH3.Fourier130
open MvPolynomial
noncomputable section

theorem main_nonintegral_local_witness131 {r a b c p g s : ℕ} {I : Type*} [DecidableEq I]
    {owner : Fin r → I} {slice : Fin c → I} {batch : I}
    (sliceOrder : Fin p ≃ Slices slice batch)
    (hp : 0 < p) (hpb : p ≤ b) (hg : 1 ≤ g) (hs : 0 < s) (hsp : s < p)
    (ha : 2*g+3 ≤ a) (hr : r ≤ a*b)
    (hlo : g*p+s ≤ r) (hbudget : (g*p+s)*b ≤ p*(a*b-r))
    (huse : Fintype.card (Labels owner batch) ≤ g*p+s) :
    ∃ pivot : Fin r → Fin b, ∃ z : Raw r a b c,
      Function.Injective ((literalBatchV owner slice batch pivot).map
        (eval (supported owner slice z))).mulVec ∧
      (∀ t : Labels owner batch, yAt z t.val = basisSecond (pivot t.val)) := by
  classical
  have hb : 0 < b := hp.trans_le hpb
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let : NeZero b := ⟨Nat.ne_of_gt hb⟩
  let O := Fin (g-1)
  let T := Fin (a-(2*g+3)) → ℂ
  let n := a-g-1
  let d := addedCount b p s
  have hg' : Fintype.card O+1 = g := by
    simp [O]
    omega
  have hdim : 5+2*Fintype.card O+Module.finrank ℂ T = a := by
    simp [O,T]
    omega
  have hs' := Nat.le_of_lt hsp
  obtain ⟨_,hdb,hcut⟩ := extra_frequency_budget131 hp hpb hs hsp
  have hd : d ≤ b := hdb.le
  obtain ⟨xi,hxp,hxnorm,hxi⟩ := main_roots130 p
  obtain ⟨zeta,hzb,hznorm,hzeta⟩ := main_roots130 b
  have hz0 : zeta ≠ 0 := by intro h; simp [h] at hznorm
  let col : MainOwner O p s → Fin b := mainSite hpb
  let w : Fin p → ℂ := mainExtra130
  let v : O → Fin p → ℂ := fun _ i => (i.val : ℂ)
  let lam : Fin b → ℂ := ownerParam131 (castSite hpb) (fun i => xi^i.val) 2
  let eta : Fin b → ℂ := ownerParam131 (castExtra (s := s) hpb) (fun i => w i.val) (-1)
  let mu : Fin b → O → ℂ := fun j o => ownerParam131 (castSite hpb) (v o) (-1) j
  obtain ⟨hlam,hBase⟩ := mainBase_owner131 xi hxi hxnorm (castSite hpb)
  obtain ⟨heta,hExtra⟩ := mainExtra_owner131 (castExtra (s := s) hpb)
  have hOrd (o : O) (i : Fin p) (j : Fin b) :
      v o i = mu j o ↔ castSite hpb i = j := mainOrdinary_owner131 (castSite hpb) i j
  let own (j : Fin b) (t : SiteOwners col j) : MainSpace O T :=
    mainOwnerMark xi w v t.val
  let π := fun j => assembledColumn (Tail := T) (lam j) (eta j) (quarter130*zeta^j.val) (mu j)
  have hsF (j : Fin b) : LinearIndependent ℂ (own j) ∧ ∀ i, π j (own j i) = 0 :=
    siteFamily_of_actual col (mainSite_class_injective hpb) j xi w v
      (lam j) (eta j) (quarter130*zeta^j.val) (mu j) (hlam j) (heta j)
      (fun i h => (hBase i j).2 h) (fun i h => (hExtra i j).2 h) (fun o i h => (hOrd o i j).2 h)
  let roster (j : Fin b) : KernelRoster (π j) n (own j) :=
    Classical.choice (assembled_kernel_roster (lam j) (eta j) (quarter130*zeta^j.val) (mu j)
      (hlam j) (mul_ne_zero quarter_ne_zero130 (pow_ne_zero _ hz0))
      hdim hg' (own j) (hsF j).1 (hsF j).2)
  let B (j : Fin b) := (roster j).basis
  let pre : MainOwner O p s ↪ Fin b × Fin n := collectSlots col (fun j => (roster j).slot)
  have hmark (t : MainOwner O p s) :
      mainCarryFirst (d := d) B (.inl (pre t)) = mainOwnerMark (Tail := T) xi w v t :=
    collected_first_mark col (fun j => (roster j).slot) (fun j i => (B j i : MainSpace O T))
      (mainOwnerMark xi w v) (fun j t => (roster j).owner_eq t) t
  have hLI := mainPhysicalColumns_linearIndependent (d := d) hxp hzb hxi hzeta hs' hd hcut
    quarter_ne_zero130 (by rw [quarter_norm130]; norm_num)
    lam eta mu w v (fun k _ => main_extra_guards130 k) hlam heta
    (main_pivot_quarter130 hxnorm hznorm) col
    (fun j i h => ((hBase i j).1 h).symm)
    (fun j i h => ((hExtra i j).1 h).symm)
    (fun o j i h => ((hOrd o i j).1 h).symm) B
  let chart := mainCoordinates (O := O) (Tail := T) a hdim
  have hR := main_readout_independent B chart col pre xi zeta w v hmark hLI
  have hcapacity : Fintype.card (MainOwner O p s) = g*p+s := by
    rw [mainOwner_card131 hp hs',hg']
  have hHi : r ≤ Fintype.card (Fin b × Fin n) + Fintype.card (MainMarked b d) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mainMarked_card131 hb hd]
    simpa [n,d,Nat.mul_comm] using physical_count hp hs' (by omega : g+1≤a) hr hbudget
  obtain ⟨use⟩ := Function.Embedding.nonempty_of_card_le (huse.trans_eq hcapacity.symm)
  apply local_witness_of_physical_roster sliceOrder pre use col hb (hcapacity.trans_le hlo)
    hHi (chart ∘ mainCarryFirst B) (mainCarrySecond zeta) (mainOwnerCode xi)
  · intro t
    change basisSecond (pre t).1 = basisSecond (col t)
    rfl
  · exact hR

#print axioms main_nonintegral_local_witness131
end
end RectangularH3.FortyEight.Fourier.Main
