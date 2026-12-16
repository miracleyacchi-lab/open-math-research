import ProbeGrid

/-! Endpoint transport only. No nonlinear substitutions at a rank test. -/
namespace RectangularH3.OneSided.Twin
noncomputable section
variable {a b c r : ℕ} {P Q I : Type*} [Fintype P] [Fintype Q] [Fintype I]

def pullCube (F : Cube a b c)
    (E : (P → ℂ) ≃ₗ[ℂ] (Fin b → ℂ)) (D : (Q → ℂ) ≃ₗ[ℂ] (Fin c → ℂ)) :
    Probes ℂ (Fin a → ℂ) (P → ℂ) (Q → ℂ) where
  toFun x :=
    { toFun := fun y => (F x (E y)).comp D.toLinearMap
      map_add' := by intro y w; apply LinearMap.ext; intro z; simp
      map_smul' := by intro t y; apply LinearMap.ext; intro z; simp }
  map_add' := by
    intro x x'
    apply LinearMap.ext; intro y
    apply LinearMap.ext; intro z
    change F (x+x') (E y) (D z) = F x (E y) (D z) + F x' (E y) (D z)
    simp
  map_smul' := by
    intro t x
    apply LinearMap.ext; intro y
    apply LinearMap.ext; intro z
    change F (t • x) (E y) (D z) = t • F x (E y) (D z)
    simp

theorem transported_grid (hb : Fintype.card P=b) (hc : Fintype.card Q=c)
    (hr : Fintype.card I=r)
    (x : I → Fin a → ℂ) (y : I → P → ℂ) (z : I → Q → ℂ)
    (h : ∀ F : Probes ℂ (Fin a → ℂ) (P → ℂ) (Q → ℂ), Annihilates F x y z → F=0) :
    GridSpan a b c r := by
  let E := LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFinOfCardEq hb).symm
  let D := LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFinOfCardEq hc).symm
  let e := Fintype.equivFinOfCardEq hr
  apply probe_grid (x ∘ e.symm) (E ∘ y ∘ e.symm) (D ∘ z ∘ e.symm)
  intro F hf
  have hk : Annihilates (pullCube F E D) x y z := by
    refine ⟨?_,?_,?_⟩
    · intro i t; change F t (E (y i)) (D (z i)) = 0; simpa using hf.armA (e i) t
    · intro i t; change F (x i) (E t) (D (z i)) = 0; simpa using hf.armB (e i) (E t)
    · intro i t; change F (x i) (E (y i)) (D t) = 0; simpa using hf.armC (e i) (D t)
  have he := h (pullCube F E D) hk
  apply LinearMap.ext; intro u
  apply LinearMap.ext; intro v
  apply LinearMap.ext; intro w
  obtain ⟨v,rfl⟩ := E.surjective v
  obtain ⟨w,rfl⟩ := D.surjective w
  change pullCube F E D u v w=0
  rw [he]
  rfl

#print axioms transported_grid
end
end RectangularH3.OneSided.Twin
