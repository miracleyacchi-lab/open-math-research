import ShortLiteral130
import MainColumnZero129

/-! Full elimination of the actual projected short-site relation, before
    restoring the independent baseline kernel radials. No virtual direction
    is in the literal input equation. -/
namespace RectangularH3.FortyEight.FourierShort
open scoped BigOperators
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129
noncomputable section

set_option maxHeartbeats 200000 in
theorem short_projected_coefficients_zero {p q s d : ℕ} {H : Type*}
    [NeZero p] [NeZero q] [Fintype H] [DecidableEq H]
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
    (hzero : ∀ j i, siteSum (u*zeta^j.val) (lam j) dummy alpha (own j) (coeff j)
      (shortResidual (fun a : Fin p => xi ^ a.val) (β j) wts (γ j) (charAt (n := p) xi) (rad j)) i = 0) :
    coeff = 0 ∧ β = 0 ∧ γ = 0 ∧ rad = 0 ∧ ∀ a i, i ∈ marked129 q d → x a i = 0 := by
  let eta (j : Fin q) := (u*zeta^j.val)/(u*zeta^j.val - lam j)
  have Heta (j : Fin q) : eta j ≠ 1 := forced_eta_ne_one (hgap j) (hlam j)
  have Hcol (j : Fin q) (a : Fin p) :
      RectangularH3.FortyEight.Fourier.Main.physicalColumn (lam j) (eta j) (u * zeta ^ j.val) (fun a : Fin p => xi ^ a.val)
        (β j) wts (γ j) (charAt (n := p) xi) (rad j) a = (0,0) :=
    physicalChart_of_shortSite (H := H) (I := Fin p) (P := Fin p)
      (u*zeta^j.val) (lam j) dummy (hgap j) (hlam j) alpha (own j)
      (coeff j) (fun a => xi^a.val) (β j) wts (γ j) (charAt (n := p) xi) (rad j)
      (hdummy j) (hzero j) a
  obtain ⟨Hb, Hg, Hr, Hx⟩ := RectangularH3.FortyEight.Fourier.Main.main_columns_zero (p := p) (q := q) (s := s) (d := d)
    hx hz hxi hzeta hs hd hbudget hu hun lam eta wts hw β γ rad x hlam Heta hpiv
    hβowner hγowner hmask hrad Hcol
  refine ⟨?_,Hb,Hg,Hr,Hx⟩
  have Hrest (j : Fin q) :
      shortResidual (fun a : Fin p => xi ^ a.val) (β j) wts (γ j)
        (charAt (n := p) xi) (rad j) = 0 := by
    funext i
    simp [shortResidual, Hb, Hg, Hr]
  have hOrd (j : Fin q) (i : Fin p) :
      siteSum (u*zeta^j.val) (lam j) dummy alpha (own j) (coeff j) 0 i = 0 := by
    simpa only [Hrest j] using hzero j i
  funext j
  change coeff j = 0
  cases he : own j with
  | none =>
    exact ordinary_coefficients_none (u*zeta^j.val) (lam j) dummy alpha (coeff j) 0
      (fun i => by simpa only [he] using hOrd j i)
  | some o =>
    obtain ⟨h,i⟩ := o
    have hdj := hdummy j h i he
    apply ordinary_coefficients_owner (u*zeta^j.val) (lam j) alpha h i
      (coeff j) (halpha h) (hown j h i he)
    intro k
    simpa only [he, hdj] using hOrd j k

#print axioms short_projected_coefficients_zero
end
end RectangularH3.FortyEight.FourierShort
