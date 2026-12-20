import SixOneGlobalEtaReceiver
import SixOneLiteralIntegratedM
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix Polynomial
open scoped BigOperators Matrix
noncomputable section
variable {A B C D T F : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [Fintype D] [Fintype T] [Fintype F]
  {L K : A → Type*} [∀ g,Fintype (L g)] [∀ g,Fintype (K g)]
  {J : D → Type*} [∀ d,Fintype (J d)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Same-mark readback of the globally lifted receiver matrix. The only
rank input is the actual block limit, prior to choosing the single eta. -/
theorem actualEta_hreceiver
    (P : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (thirdQ : (ownerIndex A C K → ℂ) →ₗ[ℂ] V) (e : V ≃ₗ[ℂ] (T → ℂ))
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (base shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ)
    (W : Matrix (Sigma J) F ℂ) (same : Sigma J → Bool)
    (hc : ∀ j, same j = true → base (nb j.1 j.2) - base (owner j.1) = 0)
    (hd : ∀ j, (SixOneEta.den (same j) (base (nb j.1 j.2) - base (owner j.1))
      (shift (nb j.1 j.2) - shift (owner j.1))).eval 0 ≠ 0)
    (hzero : Function.Surjective (fun u => thirdQ
      ((fromCols (actualSixOneO P y z)
        ((Matrix.of fun (r : ownerIndex A C K) (j : Sigma J) => (
          P r.1 (y (nb j.1 j.2)) r.2.1 * z (owner j.1) r.2.2) *
          (if same j then (vel (nb j.1 j.2) r.1 - vel (owner j.1) r.1) /
            (shift (nb j.1 j.2) - shift (owner j.1)) else 0)) * W)).mulVec u))) :
    ∃ η : ℂ, η ≠ 0 ∧
      (∀ d j, base (nb d j) - base (owner d) +
        η * (shift (nb d j) - shift (owner d)) ≠ 0) ∧
      Function.Surjective (fun u => thirdQ
        ((fromCols (actualSixOneO P y z)
          (actualSixOneProjectedBC P (fun l g => η * vel l g) owner nb
            (fun d j => base (nb d j) - base (owner d) +
              η * (shift (nb d j) - shift (owner d))) y z * W)).mulVec u)) := by
  classical
  let _ : Fintype (ownerIndex A C K) :=
    inferInstanceAs (Fintype (Sigma (fun g : A => K g × C)))
  let Q := LinearMap.toMatrix' (e.toLinearMap.comp thirdQ)
  let Y : Matrix (ownerIndex A C K) (Sigma J) ℂ := fun r j =>
    P r.1 (y (nb j.1 j.2)) r.2.1 * z (owner j.1) r.2.2
  let dv : Matrix (ownerIndex A C K) (Sigma J) ℂ := fun r j =>
    vel (nb j.1 j.2) r.1 - vel (owner j.1) r.1
  let dc : Sigma J → ℂ := fun j => base (nb j.1 j.2) - base (owner j.1)
  let du : Sigma J → ℂ := fun j => shift (nb j.1 j.2) - shift (owner j.1)
  have hQ (v : ownerIndex A C K → ℂ) : Q.mulVec v = e (thirdQ v) :=
    LinearMap.toMatrix'_mulVec _ _
  have hh : Function.Surjective
      (Q * fromCols (actualSixOneO P y z)
        ((Matrix.of fun i j => Y i j * (if same j then dv i j / du j else 0)) * W)).mulVec := by
    intro t
    obtain ⟨u,hu⟩ := hzero (e.symm t)
    use u
    rw [← Matrix.mulVec_mulVec, hQ]
    exact (congrArg (fun v => e v) hu).trans (e.apply_symm_apply t)
  obtain ⟨η,hη,hden,h⟩ :=
    globalEta_receiver_surjective Q (actualSixOneO P y z) Y dv W same dc du hc hd hh
  let s : (d : D) → J d → ℂ := fun d j => dc ⟨d,j⟩ + η * du ⟨d,j⟩
  have hr : (Matrix.of fun i j => Y i j * (η * dv i j / (dc j + η * du j))) =
      actualSixOneProjectedBC P (fun l g => η * vel l g) owner nb s y z := by
    ext i j
    change (P i.1 (y (nb j.1 j.2)) i.2.1 * z (owner j.1) i.2.2) *
      (η * (vel (nb j.1 j.2) i.1 - vel (owner j.1) i.1) / s j.1 j.2) =
      (s j.1 j.2)⁻¹ * (η * vel (nb j.1 j.2) i.1 - η * vel (owner j.1) i.1) *
      P i.1 (y (nb j.1 j.2)) i.2.1 * z (owner j.1) i.2.2
    rw [div_eq_mul_inv, mul_sub]
    ring
  rw [hr] at h
  refine ⟨η,hη,fun d j => hden ⟨d,j⟩,?_⟩
  intro t
  obtain ⟨w,hw⟩ := h (e t)
  use w
  rw [← Matrix.mulVec_mulVec,hQ] at hw
  exact e.injective hw
end
end RectangularH3.FirstAxes.SixOne
