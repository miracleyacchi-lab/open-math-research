import MainChart129
import FourierFiniteChart129

/-! In the isolated main conic model, a zero relation forces all actual
    coded-arm and added radial coefficients to vanish. This is a
    projected-coordinate result, not a construction of the global raw matrix. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129
noncomputable section

set_option maxHeartbeats 140000 in
theorem main_columns_zero {p q s d : ℕ} [NeZero p] [NeZero q]
    {xi zeta u : ℂ} (hx : xi ^ p = 1) (hz : zeta ^ q = 1)
    (hxi : Function.Injective (fun a : Fin p => xi ^ a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta ^ j.val))
    (hs : s ≤ p) (hd : d ≤ q) (hbudget : s*q + d*p ≤ p*q)
    (hu : u ≠ 0) (hun : ‖u‖ ≤ (1/2 : ℝ))
    (lam η : Fin q → ℂ) (w : Fin p → ℂ)
    (hw : ∀ k ∈ marked129 p s,
      w k ≠ 0 ∧ w k ≠ 1 ∧ ‖u*w k/(w k-1)‖ ≤ (1/2 : ℝ))
    (β γ rad : Fin q → Fin p → ℂ) (x : Fin p → Fin q → ℂ)
    (hlam : ∀ j, lam j ≠ 0) (hη : ∀ j, η j ≠ 1)
    (hpiv : ∀ (a : Fin p) (j : Fin q), pivot xi zeta u a j ≠ 0)
    (hβowner : ∀ (j : Fin q) (a : Fin p), xi ^ a.val = lam j → β j a = 0)
    (hγowner : ∀ j k, w k = η j → γ j k = 0)
    (hmask : ∀ k, k ∉ marked129 p s → ∀ j, γ j k = 0)
    (hrad : ∀ a j, rad j a = ∑ i ∈ marked129 q d, charAt zeta i j * x a i)
    (hzero : ∀ j a,
      physicalColumn (lam j) (η j) (u * zeta ^ j.val) (fun a => xi ^ a.val) (β j) w (γ j)
        (charAt xi) (rad j) a = (0, 0)) :
    β = 0 ∧ γ = 0 ∧ rad = 0 ∧ ∀ a i, i ∈ marked129 q d → x a i = 0 := by
  obtain ⟨h, z, v, hrec, hout, hsource, hsink, hZ, _hV⟩ :=
    mainChart_cyclic (p := p) (q := q) hx hz hxi hzeta lam η w β γ rad x (marked129 p s) (marked129 q d)
      hlam hη hpiv hmask hrad hzero
  have hC : ∀ k i, h k i = 0 ∧ z k i = 0 ∧ v k i = 0 :=
    scalar_periods_zero_fin129 (e := p) (b := q) (s := s) (d := d)
      hs hd hbudget u hu hun w hw h z v hrec hout
      (fun k i hk => hsource k hk i) hsink
  have hzz (k : Fin p) : z k = fun _ => 0 :=
    funext fun i => (hC k i).2.1
  have hnorm (j : Fin q) (k : Fin p) : normalizedExtra (η j) w (γ j) k = 0 := by
    rw [← hZ k j, hzz k]
    simp only [synth, mul_zero, Finset.sum_const_zero]
  have hphysical (j : Fin q) : β j = 0 ∧ γ j = 0 ∧ rad j = 0 :=
    physicalCoefficients_of_normalized_zero (I := Fin p) (K := Fin p) (lam j) (η j) (u * zeta ^ j.val)
      (fun a => xi ^ a.val) (β j) w (γ j) (charAt (n := p) xi) (rad j)
      (hlam j) (hη j) (fun a => hpiv a j) (hβowner j) (hγowner j) (hzero j) (hnorm j)
  refine ⟨funext fun j => (hphysical j).1, funext fun j => (hphysical j).2.1,
    funext fun j => (hphysical j).2.2, ?_⟩
  intro a i hi
  have he : synth zeta (fun l => if l ∈ marked129 q d then x a l else 0) =
      synth zeta (fun _ => 0) := by
    funext j
    rw [synth_mask zeta (marked129 q d) (x a) j, ← hrad a j, (hphysical j).2.2]
    simp only [Pi.zero_apply, synth, mul_zero, Finset.sum_const_zero]
  have hp := congrFun ((synth_bijective (n := q) hzeta).1 he) i
  simpa only [if_pos hi] using hp

#print axioms main_columns_zero
end
end RectangularH3.FortyEight.Fourier.Main
