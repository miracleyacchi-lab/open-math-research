import MixedContactStationary
import Target

/-! The literal actual-coordinate consumer of a common-mark coded-arm open.
It uses the previously checked maximum-rank polynomial section and orbit
weights directly, avoiding the long legacy import chain. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Submodule
open scoped Matrix BigOperators
noncomputable section
variable {r a b c : ℕ}

theorem rawJac_move129 (z : Marks r a b c → ℂ) (g : Equiv.Perm (Fin r))
    (u : Velocity r a b c → ℂ) :
    ((rawJac r a b c).map (eval (z ∘ markAction a b c g))).mulVec
      (u ∘ velAction a b c g) = ((rawJac r a b c).map (eval z)).mulVec u := by
  funext ⟨i,j,k⟩
  have h₁ := congrFun (congrFun (jac_slice (z ∘ markAction a b c g)
    (u ∘ velAction a b c g) k) j) i
  have h₂ := congrFun (congrFun (jac_slice z u k) j) i
  rw [h₁,h₂]
  simp only [Finset.sum_apply]
  exact Equiv.sum_comp g (fun t =>
    (z (.inr (t,k)) • actual z t u +
      u (t,.inr (.inr k)) • radial (xAt z t) (yAt z t)) j i)

/-- Orbit-weighted extension of a single actual kernel relation at
maximal Jacobian rank, in the exact types of `triple_select`. -/
theorem actual_velocity_orbit129 (z : Marks r a b c → ℂ)
    (hr : LinearIndependent ℂ (fun t => radial (xAt z t) (yAt z t)))
    (hm : ∀ x, Gale.rankC ((rawJac r a b c).map (eval x)) ≤
      Gale.rankC ((rawJac r a b c).map (eval z)))
    (v : Velocity r a b c → ℂ)
    (hv : ((rawJac r a b c).map (eval z)).mulVec v = 0) :
    ∃ w : Velocity r a b c → MvPolynomial (Marks r a b c) ℂ,
      eval z ∘ w = v ∧
      (∀ x g, eval (x ∘ markAction a b c g) ∘ w = (eval x ∘ w) ∘ velAction a b c g) ∧
      (∀ x, ((rawJac r a b c).map (eval x)).mulVec (eval x ∘ w) = 0) := by
  classical
  let G := Equiv.Perm (Fin r)
  let τ : G → _ := markAction a b c
  let θ : G → _ := velAction a b c
  have hτ (g h : G) : τ (g*h) = τ g * τ h := by
    apply Equiv.ext
    intro p
    cases p <;> rfl
  have hθ (g h : G) : θ (g*h) = θ g * θ h := rfl
  have hτ1 : τ 1 = 1 := by
    apply Equiv.ext
    intro p
    cases p <;> rfl
  have hθ1 : θ 1 = 1 := rfl
  have hz (g : G) (h : g ≠ 1) : z ∘ τ g ≠ z := by
    intro he
    apply h
    apply Equiv.ext
    intro i
    apply hr.injective
    change radial (xAt (z ∘ τ g) i) (yAt (z ∘ τ g) i) =
      radial (xAt z i) (yAt z i)
    rw [he]
  obtain ⟨D,hD,h₀⟩ := orbit_delta28 τ z hz
  obtain ⟨u,hu,hu'⟩ := section_at_max28 _ z hm v hv
  have hker := kernel_identity28 _ _ hu'
  have hk (x) : ((rawJac r a b c).map (eval x)).mulVec (eval x ∘ u) = 0 :=
    kernel_eval _ _ hker x
  let w : Velocity r a b c → MvPolynomial (Marks r a b c) ℂ :=
    fun j => ∑ g : G, rename (τ g) (D * u (θ g⁻¹ j))
  have hw (x) (j) : eval x (w j) =
      ∑ g : G, eval (x ∘ τ g) D * eval (x ∘ τ g) (u (θ g⁻¹ j)) := by
    simp [w,eval_rename]
  refine ⟨w,?_,?_,?_⟩
  · rw [← hu]
    funext j
    rw [Function.comp_apply,hw,Finset.sum_eq_single 1]
    · simp [hτ1,hθ1,hD]
    · intro g _ hg
      rw [h₀ g hg,zero_mul]
    · simp
  · intro x g
    funext j
    simp only [Function.comp_apply,hw]
    rw [← Equiv.sum_comp (Equiv.mulLeft g)
      (fun h => eval (x ∘ τ h) D * eval (x ∘ τ h) (u (θ h⁻¹ (θ g j))))]
    apply Finset.sum_congr rfl
    intro h _
    rw [Equiv.coe_mulLeft,hτ,← Equiv.Perm.mul_apply,← hθ,_root_.mul_inv_rev,inv_mul_cancel_right]
    rfl
  · intro x
    have he : eval x ∘ w = ∑ g : G, eval (x ∘ τ g) D •
        ((eval (x ∘ τ g) ∘ u) ∘ θ g⁻¹) := by
      funext j
      simp only [Function.comp_apply,hw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    let J := ((rawJac r a b c).map (eval x)).mulVecLin
    change J _ = 0
    apply LinearMap.mem_ker.mp
    rw [he]
    apply Submodule.sum_mem
    intro g _
    apply Submodule.smul_mem
    apply LinearMap.mem_ker.mpr
    have hmoved := rawJac_move129 x g ((eval (x ∘ τ g) ∘ u) ∘ θ g⁻¹)
    have hcomp : ((eval (x ∘ τ g) ∘ u) ∘ θ g⁻¹) ∘
        velAction a b c g = eval (x ∘ τ g) ∘ u := by
      funext j
      change eval (x ∘ τ g) (u (θ g⁻¹ (θ g j))) = eval (x ∘ τ g) (u j)
      rw [← Equiv.Perm.mul_apply, ← hθ, inv_mul_cancel, hθ1]
      rfl
    rw [hcomp, show markAction a b c g = τ g from rfl, hk] at hmoved
    exact hmoved.symm

def FourierCodeOpen129 (r a b c : ℕ) : Prop :=
  Contact.Generic (fun z : Marks r a b c → ℂ => Function.Injective (codedSecond z))

/-- Only a nonzero actual pair witness is needed on the defect open.
Combining the three premises does not choose separate pair placements. -/
theorem nonstationary_word_from_code129 (hcode : FourierCodeOpen129 r a b c)
    (hpair : Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∃ v : Velocity r a b c → ℂ, ((rawJac r a b c).map (eval z)).mulVec v = 0 ∧
        ∃ i, (allRadials z).mkQ (actual z i v) ≠ 0))
    (hrad : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun t => radial (xAt z t) (yAt z t))))
    (hmax : Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∀ x, Gale.rankC ((rawJac r a b c).map (eval x)) ≤
        Gale.rankC ((rawJac r a b c).map (eval z)))) :
    ∃ w : Velocity r a b c → MvPolynomial (Marks r a b c) ℂ,
      (∀ x g, eval (x ∘ markAction a b c g) ∘ w = (eval x ∘ w) ∘ velAction a b c g) ∧
      (∀ x, ((rawJac r a b c).map (eval x)).mulVec (eval x ∘ w) = 0) ∧
      (∃ (z : Marks r a b c → ℂ) (i : Fin r), xAt z i ≠ 0 ∧
        (fun j => eval z (w (i,.inl j))) ∉ span ℂ {xAt z i}) := by
  obtain ⟨z,⟨⟨⟨hc,⟨v,hv,hv'⟩⟩,hr⟩,hm⟩⟩ := (((hcode.and hpair).and hrad).and hmax).nonempty
  obtain ⟨i,hi⟩ := first_witness_of_codedSecond z hc v hv hv'
  obtain ⟨w,hw,he,hk⟩ := actual_velocity_orbit129 z hr hm v hv
  have hx : xAt z i ≠ 0 := by
    intro hx
    apply hr.ne_zero i
    funext j k
    change yAt z i j * xAt z i k = 0
    rw [congrFun hx k, Pi.zero_apply, mul_zero]
  refine ⟨w,he,hk,z,i,hx,?_⟩
  have hre : (fun j => eval z (w (i,.inl j))) = (fun j => v (i,.inl j)) := by
    funext j
    exact congrFun hw (i,.inl j)
  rw [hre]
  exact hi

#print axioms rawJac_move129
#print axioms actual_velocity_orbit129
#print axioms nonstationary_word_from_code129
end
end RectangularH3.FortyEight.Mixed
