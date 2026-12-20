import SharedSpineContactCancel

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap

private abbrev Jet := ℂ × ℂ
private def jmul (u v : Jet) : Jet := ⟨u.1*v.1, u.1*v.2+u.2*v.1⟩
private def jadd (u v : Jet) : Jet := ⟨u.1+v.1,u.2+v.2⟩

/-- The exact first-order jet of the original pair derivative as the
same x,y are moved by η. No arbitrary Hessian is substituted. -/
def pairDerivativeJet {a b : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ)
    (η ρ : Vel a b) : Fin a → Fin b → Jet :=
  fun i j =>
    jadd (jmul ⟨ρ.1 i, 0⟩ ⟨y j, η.2 j⟩)
      (jmul ⟨x i, η.1 i⟩ ⟨ρ.2 j, 0⟩)

/-- Evaluate by the moving form G + ε Gdot. -/
def formJet {a b : ℕ} (G Gdot : Dual ℂ (Pair a b))
    (D : Fin a → Fin b → Jet) : Jet :=
  ⟨G (fun i j => (D i j).fst),
    G (fun i j => (D i j).snd) + Gdot (fun i j => (D i j).fst)⟩

theorem formJet_pairDerivative_snd {a b : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ)
    (η ρ : Vel a b) (G Gdot : Dual ℂ (Pair a b)) :
    (formJet G Gdot (pairDerivativeJet x y η ρ)).snd =
      G (pairD η.1 ρ.1 η.2 ρ.2) + Gdot (pairD x ρ.1 y ρ.2) := by
  have h₁ : (fun i j => (pairDerivativeJet x y η ρ i j).fst) = pairD x ρ.1 y ρ.2 := by
    funext i j
    rfl
  have h₂ : (fun i j => (pairDerivativeJet x y η ρ i j).snd) = pairD η.1 ρ.1 η.2 ρ.2 := by
    funext i j
    simp [pairDerivativeJet, jadd, jmul, pairD]
  change G _ + Gdot _ = _
  rw [h₁,h₂]

/-- PROOF.md's common radical deduction from actual same-family jets.
The geometric input hjet is specifically the moving singularity equation
for members of the original P_i, with dot T = 0 and Gdot in range T. -/
theorem common_radical_of_same_family_jet {a b c : ℕ}
    (x : Fin a → ℂ) (y : Fin b → ℂ) (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b))
    (U : Submodule ℂ (Vel a b)) (F : Dual ℂ (Pair a b))
    (Pi : Submodule ℂ (Dual ℂ (Pair a b))) (hF : F ∈ Pi)
    (hjet : ∀ (η : U) (w : Fin c → ℂ),
      (U.subtype.dualMap.comp (rawThirdEval x y T)).flip η = 0 →
      (∀ ρ : U, (T w) (pairD x ρ.val.1 y ρ.val.2) +
        F (pairD η.val.1 ρ.val.1 η.val.2 ρ.val.2) = 0) →
      ∀ G ∈ Pi, ∃ g : Fin c → ℂ, ∀ ρ : U,
        formJet G (T g) (pairDerivativeJet x y η.val ρ.val) = 0)
    (η : U) (hη : (U.subtype.dualMap.comp (rawThirdEval x y T)).flip η = 0) :
    (∀ ρ : U, (U.subtype.dualMap.comp (rawThirdEval x y T)).flip ρ = 0 →
      F (pairD η.val.1 ρ.val.1 η.val.2 ρ.val.2) = 0) ↔
    ∀ G ∈ Pi, ∀ ρ : U, (U.subtype.dualMap.comp (rawThirdEval x y T)).flip ρ = 0 →
      G (pairD η.val.1 ρ.val.1 η.val.2 ρ.val.2) = 0 := by
  constructor
  · intro h G hG
    have hc := rawThird_cancel_hessian x y T U F 0 η
      (fun ρ hρ => by simpa only [LinearMap.zero_apply, zero_add] using h ρ hρ)
    obtain ⟨w,hw⟩ := hc
    obtain ⟨g,hg⟩ := hjet η w hη
      (fun ρ => by simpa only [LinearMap.zero_apply, zero_add] using hw ρ) G hG
    intro ρ hρ
    have hZ := congrArg (fun v : Jet => v.snd) (hg ρ)
    change (formJet G (T g) (pairDerivativeJet x y η.val ρ.val)).snd = 0 at hZ
    rw [formJet_pairDerivative_snd] at hZ
    have hT := DFunLike.congr_fun hρ g
    change (T g) (pairD x ρ.val.1 y ρ.val.2) = 0 at hT
    simpa only [hT, add_zero] using hZ
  · exact fun h => h F hF

#print axioms formJet_pairDerivative_snd
#print axioms common_radical_of_same_family_jet
end RectangularH3.SharedSpine.Literal
