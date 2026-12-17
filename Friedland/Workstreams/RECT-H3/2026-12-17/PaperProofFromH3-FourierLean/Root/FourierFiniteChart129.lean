import FourierCycleNorm129
import FourierScalarCycle129
import StationaryFourierPhysical129

/-! Join the exact finite Fourier chart to the Nat-indexed orbit solver.
There is no rank assumption about the chart, but producing its equations
from the chosen marked conics is a separate input. -/
namespace RectangularH3.Fourier129
open scoped BigOperators
open Fin.NatCast
open RectangularH3.StationaryFourier129
noncomputable section

theorem floorWord_mod129 {m n : ℕ} (hm : 0 < m) (j : ℕ) :
    floorWord m n (j % m) = floorWord m n j := by
  have hp (q : ℕ) : floorWord m n (j % m + m*q) = floorWord m n (j % m) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, floorWord_periodic hm, ih]
  simpa only [Nat.mod_add_div] using (hp (j/m)).symm

def orbitIndex129 {m : ℕ} [NeZero m] (k : Fin m) (j : ℕ) : Fin m := k + (j : Fin m)

theorem orbit_val129 {m : ℕ} [NeZero m] (k : Fin m) (j : ℕ) :
    (orbitIndex129 k j).val = (k.val+j)%m := by
  simp [orbitIndex129, Fin.val_add, Nat.add_mod_mod]

theorem orbit_prev129 {m : ℕ} [NeZero m] (k : Fin m) (j : ℕ) :
    orbitIndex129 k (j+1)-1 = orbitIndex129 k j := by
  simp only [orbitIndex129, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]

def marked129 (m n : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun k => floorWord m n k.val ≠ 0

theorem scalar_periods_zero_fin129 {e b s d : ℕ} [NeZero e] [NeZero b]
    (hs : s ≤ e) (hd : d ≤ b) (hbudget : s*b+d*e ≤ e*b)
    (u : ℂ) (hu : u ≠ 0) (hun : ‖u‖ ≤ (1/2 : ℝ))
    (w : Fin e → ℂ) (hw : ∀ k ∈ marked129 e s,
      w k ≠ 0 ∧ w k ≠ 1 ∧ ‖u*w k/(w k-1)‖ ≤ (1/2 : ℝ))
    (h z v : Fin e → Fin b → ℂ)
    (hrec : ∀ k i, h k i = u*h (k-1) (i-1)+z k i)
    (hout : ∀ k i, v k i = h k i-w k*z k i)
    (hZ : ∀ k i, k ∉ marked129 e s → z k i = 0)
    (hV : ∀ k i, i ∉ marked129 b d → v k i = 0) :
    ∀ k i, h k i = 0 ∧ z k i = 0 ∧ v k i = 0 := by
  intro k i
  have he : 0<e := Nat.pos_of_ne_zero (NeZero.ne e)
  have hb : 0<b := Nat.pos_of_ne_zero (NeZero.ne b)
  let K := orbitIndex129 k
  let J := orbitIndex129 i
  have hK (j : ℕ) : floorWord e s (K j).val = floorWord e s (k.val+j) := by
    rw [orbit_val129, floorWord_mod129 he]
  have hJ (j : ℕ) : floorWord b d (J j).val = floorWord b d (i.val+j) := by
    rw [orbit_val129, floorWord_mod129 hb]
  have hKper (j : ℕ) : K (j+e*b) = K j := by
    simp [K, orbitIndex129, Nat.cast_add]
  have hJper (j : ℕ) : J (j+e*b) = J j := by
    simp [J, orbitIndex129, Nat.cast_add]
  have hW (j : ℕ) (hj : floorWord e s (k.val+j) ≠ 0) :
      w (K j) ≠ 0 ∧ w (K j) ≠ 1 ∧ ‖u*w (K j)/(w (K j)-1)‖ ≤ (1/2 : ℝ) := by
    apply hw
    simp only [marked129, Finset.mem_filter, Finset.mem_univ, true_and, hK]
    exact hj
  have hhrec (j : ℕ) : h (K (j+1)) (J (j+1)) =
      u*h (K j) (J j)+z (K (j+1)) (J (j+1)) := by
    simpa only [K, J, orbit_prev129] using hrec (K (j+1)) (J (j+1))
  have hhZ (j : ℕ) (hj : floorWord e s (k.val+j)=0) : z (K j) (J j)=0 := by
    apply hZ
    simp only [marked129, Finset.mem_filter, Finset.mem_univ, true_and, hK, not_not]
    exact hj
  have hhV (j : ℕ) (hj : floorWord b d (i.val+j)=0) : v (K j) (J j)=0 := by
    apply hV
    simp only [marked129, Finset.mem_filter, Finset.mem_univ, true_and, hJ, not_not]
    exact hj
  let M (j : ℕ) := scalarStep129 e s k.val u (fun j => w (K j)) (j+1)
  have hM (j : ℕ) : ‖M j‖ ≤ (1/2 : ℝ) := by
    by_cases hmark : floorWord e s (k.val+(j+1))=0
    · simpa only [M, scalarStep129, if_pos hmark] using hun
    · simpa only [M, scalarStep129, if_neg hmark] using (hW (j+1) hmark).2.2
  let _ : Nonempty (Fin (e*b)) := ⟨⟨0, Nat.mul_pos he hb⟩⟩
  have hm := product_ne_one_of_norm_le_half (fun j : Fin (e*b) => M j.val)
    (fun j => hM j.val)
  rw [Fin.prod_univ_eq_prod_range] at hm
  obtain ⟨hh,hz,hv⟩ := Fourier_scalar_orbit_zero129 he hb hs hd hbudget k.val i.val u hu
    (fun j => w (K j)) (fun j => h (K j) (J j))
    (fun j => z (K j) (J j)) (fun j => v (K j) (J j))
    (fun j hj => ⟨(hW j hj).1, (hW j hj).2.1⟩)
    (by intro j; rw [hKper,hJper]) (by intro j; rw [hKper,hJper])
    (by intro j; rw [hKper,hJper]) hhrec (fun j => hout (K (j+1)) (J (j+1)))
    hhZ hhV (fun _ _ => hm)
  simpa [K,J,orbitIndex129] using And.intro (hh 0) (And.intro (hz 0) (hv 0))

theorem physical_chart_zero129 {e b s d : ℕ} [NeZero e] [NeZero b] {xi zeta : ℂ}
    (hx : xi^e=1) (hz : zeta^b=1)
    (hxi : Function.Injective (fun a : Fin e => xi^a.val))
    (hzeta : Function.Injective (fun a : Fin b => zeta^a.val))
    (hs : s ≤ e) (hd : d ≤ b) (hbudget : s*b+d*e ≤ e*b)
    (u : ℂ) (hu : u ≠ 0) (hun : ‖u‖ ≤ (1/2 : ℝ))
    (w : Fin e → ℂ) (hw : ∀ k ∈ marked129 e s,
        w k ≠ 0 ∧ w k ≠ 1 ∧ ‖u*w k/(w k-1)‖ ≤ (1/2 : ℝ))
    (h z v : Fin e → Fin b → ℂ)
    (chart :
      (∀ a j, pivot xi zeta u a j*synthTwo xi zeta h a j = synthTwo xi zeta z a j) ∧
      (∀ a j, synthTwo xi zeta v a j = synthTwo xi zeta h a j -
        synth xi (fun k => w k*synth zeta (z k) j) a) ∧
      (∀ k, k ∉ marked129 e s → ∀ j, synth zeta (z k) j=0) ∧
      (∃ x : Fin e → Fin b → ℂ, ∀ a j,
        synthTwo xi zeta v a j=∑ i∈marked129 b d, charAt zeta i j*x a i)) :
    ∀ k i, h k i = 0 ∧ z k i = 0 ∧ v k i = 0 := by
  have haux := (physical_chart_iff hx hz hxi hzeta u w
    (marked129 e s) (marked129 b d) h z v).mp chart
  exact scalar_periods_zero_fin129 hs hd hbudget u hu hun w hw h z v
    haux.1 haux.2.1 (fun k i hk => haux.2.2.1 k hk i) (fun k i hi => haux.2.2.2 k i hi)

#print axioms floorWord_mod129
#print axioms scalar_periods_zero_fin129
#print axioms physical_chart_zero129
end
end RectangularH3.Fourier129
