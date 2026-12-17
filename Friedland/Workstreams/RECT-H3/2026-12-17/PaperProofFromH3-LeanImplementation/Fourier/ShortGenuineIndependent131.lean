import ShortGenuineAssembly131

/-! All genuine short-width arms are independent with all radial copies.
The remaining inputs are the elementary site masks and honest kernel
bases, not an assumed geometric rank or a virtual direction. -/
namespace RectangularH3.FortyEight.FourierShort
open scoped BigOperators
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129
open RectangularH3.FortyEight.Fourier.Main
noncomputable section
variable {p q s d n k : ℕ} {Tail : Type*} [AddCommGroup Tail] [Module ℂ Tail]

set_option maxHeartbeats 400000 in
theorem genuine_short_independent [NeZero p] [NeZero q]
    {xi zeta u : ℂ} (hx : xi ^ p = 1) (hz : zeta ^ q = 1)
    (hxi : Function.Injective (fun a : Fin p => xi ^ a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta ^ j.val))
    (hs : s ≤ p) (hd : d ≤ q) (hbudget : s*q + d*p ≤ p*q)
    (hu : u ≠ 0) (hun : ‖u‖ ≤ (1/2 : ℝ))
    (lam : Fin q → ℂ) (dummy : ℂ) (wts : Fin p → ℂ)
    (hw : ∀ i ∈ marked129 p s,
      wts i ≠ 0 ∧ wts i ≠ 1 ∧ ‖u*wts i/(wts i-1)‖ ≤ (1/2 : ℝ))
    (alpha : Fin n → Fin p → ℂ) (own : Fin q → Option (Fin n × Fin p))
    (col : ShortOwner p s n → Fin q)
    (base : Fin q → Fin k → SqSpace n Tail)
    (hlam : ∀ j, lam j ≠ 0)
    (hgap : ∀ j, u*zeta^j.val - lam j ≠ 0)
    (hpiv : ∀ (a : Fin p) (j : Fin q), pivot xi zeta u a j ≠ 0)
    (halpha : ∀ h, Function.Injective (alpha h))
    (hdummy : ∀ j h i, own j = some (h,i) → lam j = dummy)
    (hownMask : ∀ j h i, own j = some (h,i) → col (.inr (.inr (h,i))) = j)
    (hbetaMask : ∀ (j : Fin q) (i : Fin p), xi ^ i.val = lam j → col (.inl i) = j)
    (hgammaMask : ∀ (j : Fin q) (i : Freq p s),
      wts i.val = (u*zeta^j.val)/(u*zeta^j.val - lam j) → col (.inr (.inl i)) = j)
    (hker : ∀ j l, (base j l).1 ∈ LinearMap.ker
        (siteQ (u*zeta^j.val) (lam j) alpha (own j)))
    (hlin : ∀ j, LinearIndependent ℂ (base j)) :
    LinearIndependent ℂ (shortGenuine (k := k) (d := d) xi zeta dummy alpha wts col base) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro F hF
  let β (j : Fin q) (i : Fin p) := cArm col F (.inl i) j
  let γ := cExtra col F
  let co (j : Fin q) (h : Fin n) (i : Fin p) := cArm col F (.inr (.inr (h,i))) j
  have hmask (t : ShortOwner p s n) (j : Fin q) (hj : col t = j) :
      cArm col F t j = 0 := by
    simp [cArm,paddedOffCoeff,hj]
  have hraw (j : Fin q) (i : Fin p) : shortRawColumn dummy alpha (co j)
     (base j) (cDelta col F j)
     (shortResidual (fun a : Fin p => xi ^ a.val) (β j) wts (γ j)
        (charAt (n := p) xi) (cRad col F zeta j)) i = 0 := by
    rw [← short_genuine_eval col F xi zeta dummy alpha wts base, hF]
    rfl
  have hgm (j : Fin q) (i : Fin p) (h : wts i = (u*zeta^j.val)/(u*zeta^j.val-lam j)) :
      γ j i = 0 := by
    by_cases hi : i ∈ marked129 p s
    · have ho := hgammaMask j ⟨i,hi⟩ h
      simpa [γ,cExtra,hi] using hmask (.inr (.inl ⟨i,hi⟩)) j ho
    · simp [γ,cExtra,hi]
  obtain ⟨hδ,hc,hβ,hγ,_,hx0⟩ :=
    short_raw_coefficients_zero (p := p) (q := q) (s := s) (d := d)
      hx hz hxi hzeta hs hd hbudget hu hun lam dummy wts hw alpha own co β γ
      (cRad col F zeta) (cAdded col F) base (cDelta col F) hlam hgap hpiv halpha hdummy
      (fun j h i hh => hmask _ j (hownMask j h i hh))
      (fun j i hi => hmask _ j (hbetaMask j i hi)) hgm
      (fun i hi j => by simp [γ,cExtra,hi]) (fun _ _ => rfl) hker hlin hraw
  intro idx
  cases idx with
  | inl r =>
    obtain ⟨i, r⟩ := r
    cases r with
    | inl p =>
      obtain ⟨j,l⟩ := p
      exact congrFun (congrFun (congrFun hδ j) i) l
    | inr f =>
      simpa [cAdded,f.property] using hx0 i f.val f.property
  | inr t =>
    obtain ⟨o,j⟩ := t
    have hfe : cArm col F o j.val = F (.inr ⟨o,j⟩) := by
      simp [cArm,paddedOffCoeff,j.property]
    rw [← hfe]
    cases o with
    | inl i => exact congrFun (congrFun hβ j.val) i
    | inr rest =>
      cases rest with
      | inl i =>
        simpa [γ,cExtra,i.property] using congrFun (congrFun hγ j.val) i.val
      | inr oi =>
        obtain ⟨h,i⟩ := oi
        exact congrFun (congrFun (congrFun hc j.val) h) i

#print axioms genuine_short_independent
end
end RectangularH3.FortyEight.FourierShort
