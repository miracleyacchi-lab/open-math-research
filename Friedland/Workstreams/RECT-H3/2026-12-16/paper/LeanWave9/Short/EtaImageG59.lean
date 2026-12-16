import PhysicalEtaG59
import CoreOpenG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {a b c r : ℕ}
def etaSpecialise (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) : FullPar a b c r → ℂ :=
  Sum.elim (fun (t,i) => xEta e R η (.inl t) i) p
theorem etaSpecialise_X (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (t : Lbl r a) (i : Fin a) :
    eval (etaSpecialise e R η p) (fullX t i) = xEta e R η t i := by
  cases t with
  | inl => exact eval_X _
  | inr j => by_cases h : j=i <;> simp [fullX,xG,xEta,h]
theorem etaSpecialise_Y (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (t : Lbl r a) (j : ExtendedB b) :
    eval (etaSpecialise e R η p) (fullY t j) = yG p t j := by
  cases t <;> cases j <;> simp [fullY,yG,etaSpecialise,tilted]
theorem etaSpecialise_Z (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (t : Lbl r a) (j : ExtendedC c) :
    eval (etaSpecialise e R η p) (fullZ t j) = zG p t j := by
  cases t <;> cases j <;> simp [fullZ,zG,etaSpecialise,tilted]

theorem etaSpace_image (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a)) (η : ℂ) (p : Par a b c r → ℂ)
    (f : Small a b c) (hf : f ∈ qEta e R η p) :
    ∃ q, (polyQ.map (eval (etaSpecialise e R η p))).mulVec q = idxSmallF f := by
  classical
  let M := polyQ.map (eval (etaSpecialise e R η p))
  let T : Small a b c →ₗ[ℂ] (Fin a × CornerRow b c → ℂ) :=
    ⟨⟨idxSmallF,by intros; rfl⟩,by intros; rfl⟩
  have hle : qEta e R η p ≤ (LinearMap.range M.mulVecLin).comap T := by
    apply Submodule.span_le.mpr
    intro f hf
    change ∃ q, M.mulVec q = idxSmallF f
    rcases hf with ⟨t,u,rfl⟩ | ⟨t,v,rfl⟩ | ⟨t,w,rfl⟩
    · let q (s : Deriv a b c r) := if s.1=t then s.2.elim u (fun _ => 0) else 0
      refine ⟨q,?_⟩
      rw [show M = polyQ.map (eval (etaSpecialise e R η p)) from rfl,← q_mulVec]
      apply congrArg (fun f : Full a b c => idxSmallF (quotientRows f))
      funext i j l
      rw [trueJac_act,Fintype.sum_eq_single t]
      · simp [q,addColumn,etaSpecialise_Y,etaSpecialise_Z]
      · intro s hs; simp [q,hs]
    · let q (s : Deriv a b c r) := if s.1=t then s.2.elim (fun _ => 0) (Sum.elim v (fun _ => 0)) else 0
      refine ⟨q,?_⟩
      rw [show M = polyQ.map (eval (etaSpecialise e R η p)) from rfl,← q_mulVec]
      apply congrArg (fun f : Full a b c => idxSmallF (quotientRows f))
      funext i j l
      rw [trueJac_act,Fintype.sum_eq_single t]
      · simp [q,leftEta,etaSpecialise_X,etaSpecialise_Z]
      · intro s hs; simp [q,hs]
    · let q (s : Deriv a b c r) := if s.1=t then s.2.elim (fun _ => 0) (Sum.elim (fun _ => 0) w) else 0
      refine ⟨q,?_⟩
      rw [show M = polyQ.map (eval (etaSpecialise e R η p)) from rfl,← q_mulVec]
      apply congrArg (fun f : Full a b c => idxSmallF (quotientRows f))
      funext i j l
      rw [trueJac_act,Fintype.sum_eq_single t]
      · simp [q,rightEta,etaSpecialise_X,etaSpecialise_Y]
      · intro s hs; simp [q,hs]
  exact hle hf
#print axioms etaSpace_image
end
end RectangularH3.G59
