import MainRecurrence129
import StationaryFourierPhysical129

/-! The concrete main conic column feeds the checked cyclic Fourier chart.
    No assertion about assembling whole raw pair/third marks is made here. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
open RectangularH3.StationaryFourier129
noncomputable section

set_option maxHeartbeats 140000
variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Start from the literal projected conic columns (with ordinary pivots
    already separated), transform their two equations, and retain the
    inverse syntheses needed to recover physical coefficients. -/
theorem mainChart_cyclic {xi zeta u : ℂ} (hx : xi ^ p = 1) (hz : zeta ^ q = 1)
    (hxi : Function.Injective (fun a : Fin p => xi ^ a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta ^ j.val))
    (lam η : Fin q → ℂ) (w : Fin p → ℂ)
    (β γ rad : Fin q → Fin p → ℂ) (x : Fin p → Fin q → ℂ)
    (I : Finset (Fin p)) (D : Finset (Fin q))
    (hlam : ∀ j, lam j ≠ 0) (hη : ∀ j, η j ≠ 1)
    (hpiv : ∀ (a : Fin p) (j : Fin q), pivot xi zeta u a j ≠ 0)
    (hmask : ∀ k, k ∉ I → ∀ j, γ j k = 0)
    (hrad : ∀ a j, rad j a = ∑ i ∈ D, charAt zeta i j * x a i)
    (hzero : ∀ j a,
      physicalColumn (lam j) (η j) (u * zeta ^ j.val) (fun a => xi ^ a.val) (β j) w (γ j)
        (charAt xi) (rad j) a = (0, 0)) :
    ∃ h z v : Fin p → Fin q → ℂ,
      (∀ k i, h k i = u * h (k - 1) (i - 1) + z k i) ∧
      (∀ k i, v k i = h k i - w k * z k i) ∧
      (∀ k, k ∉ I → ∀ i, z k i = 0) ∧
      (∀ k i, i ∉ D → v k i = 0) ∧
      (∀ k j, synth zeta (z k) j = normalizedExtra (η j) w (γ j) k) ∧
      (∀ a j, synthTwo xi zeta v a j = rad j a) := by
  have hlocal (j : Fin q) : ∃ H : Fin p → ℂ, ∀ a,
      H a = (u * zeta ^ j.val) * xi ^ a.val * H a +
         extraFirst (charAt xi) (normalizedExtra (η j) w (γ j)) a ∧
      rad j a = H a - extraLast (charAt xi) w (normalizedExtra (η j) w (γ j)) a := by
    have hpj (a : Fin p) : 1 - (u * zeta ^ j.val) * xi ^ a.val ≠ 0 := hpiv a j
    exact physicalColumn_recurrence (I := Fin p) (K := Fin p)
      (lam j) (η j) (u * zeta ^ j.val) (fun a : Fin p => xi ^ a.val)
      (β j) w (γ j) (charAt (n := p) xi) (rad j) (hlam j) (hη j) hpj (hzero j)
  choose H hH using hlocal
  have hm : Function.Bijective (synthTwo (p := p) (q := q) xi zeta) :=
    synthTwo_bijective (p := p) (q := q) hxi hzeta
  obtain ⟨h, hh⟩ := hm.2 (fun (a : Fin p) (j : Fin q) => H j a)
  obtain ⟨v, hv⟩ := hm.2 (fun (a : Fin p) (j : Fin q) => rad j a)
  have hrow (k : Fin p) : ∃ z : Fin q → ℂ,
      synth zeta z = (fun j => normalizedExtra (η j) w (γ j) k) :=
    (synth_bijective (n := q) hzeta).2 (fun j => normalizedExtra (η j) w (γ j) k)
  choose z hz' using hrow
  have H_eq (a : Fin p) (j : Fin q) : synthTwo xi zeta h a j = H j a :=
    congrFun (congrFun hh a) j
  have V_eq (a : Fin p) (j : Fin q) : synthTwo xi zeta v a j = rad j a :=
    congrFun (congrFun hv a) j
  have Z_eq (k : Fin p) (j : Fin q) :
      synth zeta (z k) j = normalizedExtra (η j) w (γ j) k := congrFun (hz' k) j
  have hfirst (a : Fin p) (j : Fin q) :
      synthTwo xi zeta z a j = extraFirst (charAt xi) (normalizedExtra (η j) w (γ j)) a := by
    change (∑ k, charAt xi k a * synth zeta (z k) j) = _
    simp only [extraFirst, Z_eq]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]
  have hlast (a : Fin p) (j : Fin q) :
      synth xi (fun k => w k * synth zeta (z k) j) a =
      extraLast (charAt xi) w (normalizedExtra (η j) w (γ j)) a := by
    change (∑ k, charAt xi k a * (w k * synth zeta (z k) j)) = _
    simp only [extraLast, Z_eq]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hmain (a : Fin p) (j : Fin q) :
      pivot xi zeta u a j * synthTwo xi zeta h a j = synthTwo xi zeta z a j := by
    rw [H_eq, hfirst, pivot]
    linear_combination (hH j a).1
  have htail (a : Fin p) (j : Fin q) :
      synthTwo xi zeta v a j = synthTwo xi zeta h a j -
        synth xi (fun k => w k * synth zeta (z k) j) a := by
    rw [V_eq, H_eq, hlast]
    exact (hH j a).2
  have hsource (k : Fin p) (hk : k ∉ I) (j : Fin q) : synth zeta (z k) j = 0 := by
    simp [Z_eq, normalizedExtra, hmask k hk j]
  have hr : ∃ x : Fin p → Fin q → ℂ, ∀ a j,
      synthTwo xi zeta v a j = ∑ i ∈ D, charAt zeta i j * x a i :=
    ⟨x, fun a j => (V_eq a j).trans (hrad a j)⟩
  obtain ⟨hc, hl, hs, hd⟩ :=
    (physical_chart_iff hx hz hxi hzeta u w I D h z v).mp ⟨hmain, htail, hsource, hr⟩
  exact ⟨h,z,v,hc,hl,hs,hd,Z_eq,V_eq⟩

#print axioms mainChart_cyclic
end
end RectangularH3.FortyEight.Fourier.Main
