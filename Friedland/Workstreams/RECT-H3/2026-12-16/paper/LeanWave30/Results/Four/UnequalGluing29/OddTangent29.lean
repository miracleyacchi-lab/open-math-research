import ActualPencil28

/-! A single perturbation parameter, with no common-length,
common-slope or common-exponent hypothesis. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
open OneSided
variable {m n : ℕ} {P A C : Type*}
  [Fintype P] [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

variable (a b c d : A) (t : Fin m → ℂ) (T : Fin n → ℂ) (u v : ℕ)
    (y : Fin m → P → ℂ) (Y : Fin n → P → ℂ) (Z : Fin m → C) (W : Fin n → C)

theorem mixed [DecidableEq P] {I : Type*} [Fintype I] [DecidableEq I]
    (ι : Probes ℂ A (P → ℂ) C →ₗ[ℂ] (I → ℂ)) (hι : Function.Injective ι)
    (hi : Function.Injective t) (hiT : Function.Injective T)
    (h : ∀ F : Probes ℂ A (P → ℂ) C,
      Annihilates F (tilted a b c t u 0) y Z → Annihilates F (tilted c d a T v 0) Y W →
      Extra F c t u y Z → Extra F a T v Y W → F=0) :
    ∃ e : ℂ, e≠0 ∧ ∀ F : Probes ℂ A (P → ℂ) C,
      Annihilates F (tilted a b c t u e) y Z → Annihilates F (tilted c d a T v e) Y W → F=0 := by
  let r := augmented a b c t u y Z
  let s := augmented c d a T v Y W
  let L := (r 0).prod (s 0)
  let M := (r 1-r 0).prod (s 1-s 0)
  have hL (F) (hv : L F=0) : F=0 := by
    have hr : r 0 F=0 := congrArg Prod.fst hv
    have hs : s 0 F=0 := congrArg Prod.snd hv
    obtain ⟨hr₀,hr₁⟩ := (aug_iff a b c t u y Z 0 F).mp hr
    obtain ⟨hs₀,hs₁⟩ := (aug_iff c d a T v Y W 0 F).mp hs
    exact h F hr₀ hs₀ hr₁ hs₁
  obtain ⟨e,he,hM⟩ := OneSided.Many.Symmetric.pencil (I:=I) (V:=Probes ℂ A (P → ℂ) C)
    (W:=((Arms m A P C → ℂ) × (Fin m → ((Fin m → ℂ) ⧸ LinearMap.range (observe y)))) ×
        ((Arms n A P C → ℂ) × (Fin n → ((Fin n → ℂ) ⧸ LinearMap.range (observe Y))))) ι hι L M hL
  refine ⟨e,he,fun F H K => hM F ?_⟩
  apply Prod.ext
  · exact (aug_affine a b c t u y Z e F).trans ((aug_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨H,extra_honest F a b c t u y Z e he hi H⟩)
  · exact (aug_affine c d a T v Y W e F).trans ((aug_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨K,extra_honest F c d a T v Y W e he hiT K⟩)


#print axioms mixed
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
