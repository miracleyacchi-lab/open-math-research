import ShortPhysicalZero130
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Coordinate projection of the actual raw short-width relation and
    restoration of the baseline radial coefficients. The per-column
    kernel bases and ownership roster are supplied by their own lemmas.
    This does not invent a projection or add virtual columns to the raw input. -/
namespace RectangularH3.FortyEight.FourierShort
open scoped BigOperators
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129
noncomputable section

variable {H N Tail : Type*} [Fintype H] [DecidableEq H] [Fintype N]
  [AddCommGroup Tail] [Module ℂ Tail]

abbrev PaddedShort (H Tail : Type*) := (V4 ℂ × (H → ℂ)) × Tail

/-- Column j, code i, in the original first-space coordinates. Baseline
    radials at that column have the coordinate second factor, so only its
    own list of baseline basis vectors appears here. -/
def shortRawColumn {p : ℕ} (dummy : ℂ) (alpha coeff : H → Fin p → ℂ)
    (baseline : N → PaddedShort H Tail) (δ : Fin p → N → ℂ)
    (rest : Fin p → V4 ℂ) (i : Fin p) : PaddedShort H Tail :=
  (∑ l, δ i l • baseline l) +
    (((∑ h, coeff h i • ordMark h (alpha h i) dummy) + (rest i,0)),0)

/-- Applying the actual linear column quotient kills exactly the supplied
    kernel summands, leaving the checked literal short-site equation. -/
theorem siteQ_shortRawColumn {p : ℕ} (u lam dummy : ℂ) (alpha coeff : H → Fin p → ℂ)
    (own : Option (H × Fin p)) (baseline : N → PaddedShort H Tail)
    (δ : Fin p → N → ℂ) (rest : Fin p → V4 ℂ)
    (hker : ∀ l, (baseline l).1 ∈ LinearMap.ker (siteQ u lam alpha own)) (i : Fin p) :
    siteQ u lam alpha own (shortRawColumn dummy alpha coeff baseline δ rest i).1 =
      siteSum u lam dummy alpha own coeff rest i := by
  let Q : PaddedShort H Tail →ₗ[ℂ] V2 ℂ × (H → ℂ) :=
    (siteQ u lam alpha own).comp (LinearMap.fst ℂ _ _)
  change Q (shortRawColumn dummy alpha coeff baseline δ rest i) = _
  have hzero (l : N) : Q (baseline l) = 0 := LinearMap.mem_ker.mp (hker l)
  simp only [shortRawColumn, map_add, map_sum, map_smul, hzero, smul_zero,
    Finset.sum_const_zero, zero_add]
  change siteQ u lam alpha own _ = _
  simp [siteSum, map_add, map_sum, map_smul]

set_option maxHeartbeats 200000 in
theorem short_raw_coefficients_zero {p q s d : ℕ} [NeZero p] [NeZero q]
    {xi zeta u : ℂ} (hx : xi ^ p = 1) (hz : zeta ^ q = 1)
    (hxi : Function.Injective (fun a : Fin p => xi ^ a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta ^ j.val))
    (hs : s ≤ p) (hd : d ≤ q) (hbudget : s*q + d*p ≤ p*q)
    (hu : u ≠ 0) (hun : ‖u‖ ≤ (1/2 : ℝ))
    (lam : Fin q → ℂ) (dummy : ℂ) (wts : Fin p → ℂ)
    (hw : ∀ k ∈ marked129 p s,
      wts k ≠ 0 ∧ wts k ≠ 1 ∧ ‖u*wts k/(wts k-1)‖ ≤ (1/2 : ℝ))
    (alpha : H → Fin p → ℂ) (own : Fin q → Option (H × Fin p))
    (coeff : Fin q → H → Fin p → ℂ)
    (β γ rad : Fin q → Fin p → ℂ) (x : Fin p → Fin q → ℂ)
    (baseline : Fin q → N → PaddedShort H Tail) (δ : Fin q → Fin p → N → ℂ)
    (hlam : ∀ j, lam j ≠ 0)
    (hgap : ∀ j, u*zeta^j.val - lam j ≠ 0)
    (hpiv : ∀ (a : Fin p) (j : Fin q), pivot xi zeta u a j ≠ 0)
    (halpha : ∀ h, Function.Injective (alpha h))
    (hdummy : ∀ j h i, own j = some (h,i) → lam j = dummy)
    (hown : ∀ j h i, own j = some (h,i) → coeff j h i = 0)
    (hβowner : ∀ (j : Fin q) (a : Fin p), xi ^ a.val = lam j → β j a = 0)
    (hγowner : ∀ j k, wts k = (u*zeta^j.val)/(u*zeta^j.val - lam j) → γ j k = 0)
    (hmask : ∀ k, k ∉ marked129 p s → ∀ j, γ j k = 0)
    (hrad : ∀ a j, rad j a = ∑ i ∈ marked129 q d, charAt zeta i j * x a i)
    (hker : ∀ j l, (baseline j l).1 ∈ LinearMap.ker
        (siteQ (u*zeta^j.val) (lam j) alpha (own j)))
    (hlin : ∀ j, LinearIndependent ℂ (baseline j))
    (hraw : ∀ j i, shortRawColumn dummy alpha (coeff j) (baseline j) (δ j)
      (shortResidual (fun a : Fin p => xi ^ a.val) (β j) wts (γ j)
        (charAt (n := p) xi) (rad j)) i = 0) :
    δ = 0 ∧ coeff = 0 ∧ β = 0 ∧ γ = 0 ∧ rad = 0 ∧ ∀ a i, i ∈ marked129 q d → x a i = 0 := by
  let Rest (j : Fin q) : Fin p → V4 ℂ :=
    shortResidual (fun a : Fin p => xi ^ a.val) (β j) wts (γ j)
      (charAt (n := p) xi) (rad j)
  have hprojected (j : Fin q) (i : Fin p) :
      siteSum (u*zeta^j.val) (lam j) dummy alpha (own j) (coeff j) (Rest j) i = 0 := by
    rw [← siteQ_shortRawColumn (u*zeta^j.val) (lam j) dummy alpha (coeff j)
      (own j) (baseline j) (δ j) (Rest j) (hker j), hraw j i]
    simp
  obtain ⟨Hc,Hb,Hg,Hr,Hx⟩ := short_projected_coefficients_zero
    (p := p) (q := q) (s := s) (d := d) hx hz hxi hzeta hs hd hbudget hu hun
    lam dummy wts hw alpha own coeff β γ rad x hlam hgap hpiv halpha hdummy hown
    hβowner hγowner hmask hrad hprojected
  refine ⟨?_,Hc,Hb,Hg,Hr,Hx⟩
  funext j i l
  change δ j i l = 0
  have Hrest : Rest j i = 0 := by
    simp [Rest,shortResidual,Hb,Hg,Hr]
  have hw := hraw j i
  change shortRawColumn dummy alpha (coeff j) (baseline j) (δ j) (Rest j) i = 0 at hw
  have he : ∑ n, δ j i n • baseline j n = 0 := by
    simp [shortRawColumn,Hc,Hrest] at hw
    change (∑ n, δ j i n • baseline j n) + 0 = 0 at hw
    rwa [add_zero] at hw
  exact (Fintype.linearIndependent_iff.mp (hlin j)) (δ j i) he l

#print axioms siteQ_shortRawColumn
#print axioms short_raw_coefficients_zero
end
end RectangularH3.FortyEight.FourierShort
